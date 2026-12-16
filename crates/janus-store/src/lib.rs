#![forbid(unsafe_code)]
//! Immutable path-copy radix trees. The reference bridge scans owned snapshots.
use janus_ir::Value;
use janus_ref::{Item, Location, State, Status, MAX_OUTPUT};
use std::{
    collections::{BTreeMap, BTreeSet},
    mem::size_of,
    sync::Arc,
};
type Link<T> = Option<Arc<Node<T>>>;
enum Node<T> {
    Branch(Link<T>, Link<T>),
    Leaf(T),
}
#[derive(Clone)]
struct Trie<T> {
    root: Link<T>,
}
impl<T> Default for Trie<T> {
    fn default() -> Self {
        Self { root: None }
    }
}
fn node_bytes<T>() -> usize {
    size_of::<Node<T>>() + 2 * size_of::<usize>()
}
trait Payload {
    fn payload_bytes(&self) -> usize;
}
impl Payload for Value {
    fn payload_bytes(&self) -> usize {
        self.dynamic_bytes()
    }
}
impl Payload for Item {
    fn payload_bytes(&self) -> usize {
        self.value.dynamic_bytes()
    }
}
#[cfg(test)]
impl Payload for i32 {
    fn payload_bytes(&self) -> usize {
        0
    }
}
fn branch_right(key: u32, bit: u32) -> bool {
    key & (1 << bit) != 0
}

fn right_prefix(key: u32, bit: u32) -> u32 {
    key | (1 << bit)
}

fn patch_payload(bytes: usize, previous: usize, replacement: usize) -> Option<usize> {
    let remaining = bytes.checked_sub(previous)?;
    remaining.checked_add(replacement)
}

fn patch_output_fits(current: usize, added: usize, limit: usize) -> bool {
    match current.checked_add(added) {
        Some(total) => total <= limit,
        None => false,
    }
}

// Borrow the leaf instead of cloning an opaque payload during traversal.
fn trie_lookup<T>(root: &Link<T>, key: u32, depth: u32) -> Option<&T> {
    let node = root.as_ref()?;
    match &**node {
        Node::Leaf(value) if depth == 32 => Some(value),
        Node::Branch(left, right) if depth < 32 => {
            if !branch_right(key, 31 - depth) {
                trie_lookup(left, key, depth + 1)
            } else {
                trie_lookup(right, key, depth + 1)
            }
        }
        _ => None,
    }
}

fn trie_clone_link<T>(root: &Link<T>) -> Link<T> {
    let node = root.as_ref()?;
    Some(Arc::clone(node))
}

// Return the detached path and its allocation count. Unchanged siblings
// retain their Arc, and a deletion prunes empty branches.
fn trie_change<T>(root: &Link<T>, key: u32, value: Option<T>, depth: u32) -> (Link<T>, usize) {
    if depth == 32 {
        return match value {
            Some(v) => (Some(Arc::new(Node::Leaf(v))), 1),
            None => (None, 0),
        };
    }
    let empty = None;
    let (a, b) = match root {
        Some(node) => match &**node {
            Node::Branch(a, b) => (a, b),
            _ => (&empty, &empty),
        },
        None => (&empty, &empty),
    };
    let right = branch_right(key, 31 - depth);
    let (left, sibling, allocated) = if !right {
        let (next, count) = trie_change(a, key, value, depth + 1);
        (next, trie_clone_link(b), count)
    } else {
        let (next, count) = trie_change(b, key, value, depth + 1);
        (trie_clone_link(a), next, count)
    };
    if left.is_none() && sibling.is_none() {
        (None, allocated)
    } else {
        (Some(Arc::new(Node::Branch(left, sibling))), allocated + 1)
    }
}

fn trie_replace_root<T>(root: &mut Link<T>, key: u32, value: Option<T>) -> usize {
    let (next, allocated) = trie_change(root, key, value, 0);
    *root = next;
    allocated
}

// The equality fast path and the detached root publication are a single
// operation. A false result means no allocation or root change.
fn trie_update<T: Eq>(root: &mut Link<T>, key: u32, value: Option<T>) -> (bool, usize) {
    let unchanged = match (trie_lookup(root, key, 0), value.as_ref()) {
        (None, None) => true,
        (Some(a), Some(b)) => a == b,
        _ => false,
    };
    if unchanged {
        (false, 0)
    } else {
        (true, trie_replace_root(root, key, value))
    }
}

// Resource arithmetic is completed before publishing a detached root.
fn patch_cell<T: Eq>(
    root: &mut Link<T>,
    bytes: &mut usize,
    key: u32,
    value: Option<T>,
    previous: usize,
    replacement: usize,
) -> Option<(bool, usize)> {
    let next = patch_payload(*bytes, previous, replacement)?;
    let result = trie_update(root, key, value);
    *bytes = next;
    Some(result)
}

// Dense roots have exactly the keys 0..values.len(). The caller checks
// that the length is representable before entering this constructor.
fn trie_build_dense<T: Clone + Eq>(values: &[T]) -> Link<T> {
    let mut root = None;
    let mut index = 0;
    while index < values.len() {
        let copied = values[index].clone();
        trie_update(&mut root, index as u32, Some(copied));
        index += 1;
    }
    root
}

// The heap caller supplies borrowed entries of its ordered map. The
// constructor preserves last-write semantics even for repeated keys.
fn trie_build_sparse<T: Clone + Eq>(entries: &[(u32, &T)]) -> Link<T> {
    let mut root = None;
    let mut index = 0;
    while index < entries.len() {
        let (key, value) = entries[index];
        let copied = value.clone();
        trie_update(&mut root, key, Some(copied));
        index += 1;
    }
    root
}

// A dense write either replaces an existing slot or appends precisely
// one slot. Holes, deletion and an unrepresentable new length are rejected.
fn trie_patch_dense<T: Eq>(
    root: &mut Link<T>,
    bytes: &mut usize,
    length: u32,
    key: u32,
    value: T,
    previous: usize,
    replacement: usize,
) -> Option<(bool, usize)> {
    if key > length || (key == length && length == u32::MAX) {
        return None;
    }
    patch_cell(root, bytes, key, Some(value), previous, replacement)
}

// Materialization traverses the actual immutable roots in key order.
fn trie_append_dense<T: Clone>(root: &Link<T>, depth: u32, out: &mut Vec<T>) {
    if let Some(node) = root {
        match &**node {
            Node::Leaf(value) if depth == 32 => {
                let copied = value.clone();
                out.push(copied);
            }
            Node::Branch(left, right) if depth < 32 => {
                trie_append_dense(left, depth + 1, out);
                trie_append_dense(right, depth + 1, out);
            }
            _ => {}
        }
    }
}

fn trie_insert_sparse<T: Clone>(
    root: &Link<T>,
    prefix: u32,
    depth: u32,
    out: &mut BTreeMap<u32, T>,
) {
    if let Some(node) = root {
        match &**node {
            Node::Leaf(value) if depth == 32 => {
                let copied = value.clone();
                out.insert(prefix, copied);
            }
            Node::Branch(left, right) if depth < 32 => {
                trie_insert_sparse(left, prefix, depth + 1, out);
                trie_insert_sparse(right, right_prefix(prefix, 31 - depth), depth + 1, out);
            }
            _ => {}
        }
    }
}

// Both observation adapters return fresh collections, not a mutable
// alias of a retained snapshot.
fn trie_materialize_dense<T: Clone>(root: &Link<T>, length: u32) -> Vec<T> {
    let mut out = Vec::with_capacity(length as usize);
    trie_append_dense(root, 0, &mut out);
    out
}

fn trie_materialize_sparse<T: Clone>(root: &Link<T>) -> BTreeMap<u32, T> {
    let mut out = BTreeMap::new();
    trie_insert_sparse(root, 0, 0, &mut out);
    out
}

impl<T: Clone + Eq + Payload> Trie<T> {
    fn get(&self, key: u32) -> Option<T> {
        trie_lookup(&self.root, key, 0).cloned()
    }
    fn set(&mut self, key: u32, value: Option<T>) -> usize {
        let payload = value.as_ref().map_or(0, Payload::payload_bytes);
        let (changed, allocated) = trie_update(&mut self.root, key, value);
        if changed {
            allocated * node_bytes::<T>() + payload
        } else {
            0
        }
    }
    fn patch_cell(
        &mut self,
        bytes: &mut usize,
        key: u32,
        value: Option<T>,
        previous: usize,
    ) -> Result<usize, StoreError> {
        let payload = value.as_ref().map_or(0, Payload::payload_bytes);
        let (changed, allocated) = patch_cell(&mut self.root, bytes, key, value, previous, payload)
            .ok_or(StoreError::Limit)?;
        Ok(if changed {
            allocated * node_bytes::<T>() + payload
        } else {
            0
        })
    }
    fn patch_dense_cell(
        &mut self,
        bytes: &mut usize,
        length: u32,
        key: u32,
        value: T,
        previous: usize,
    ) -> Result<usize, StoreError> {
        let payload = value.payload_bytes();
        let (changed, allocated) =
            trie_patch_dense(&mut self.root, bytes, length, key, value, previous, payload)
                .ok_or(StoreError::Limit)?;
        Ok(if changed {
            allocated * node_bytes::<T>() + payload
        } else {
            0
        })
    }
    fn each(&self, mut f: impl FnMut(u32, T)) {
        fn visit<T: Clone>(n: &Link<T>, key: u32, depth: u32, f: &mut impl FnMut(u32, T)) {
            match n.as_deref() {
                None => {}
                Some(Node::Leaf(v)) => f(key, v.clone()),
                Some(Node::Branch(a, b)) => {
                    visit(a, key, depth + 1, f);
                    visit(b, right_prefix(key, 31 - depth), depth + 1, f);
                }
            }
        }
        visit(&self.root, 0, 0, &mut f);
    }
    fn account(&self, seen: &mut BTreeSet<usize>) -> usize {
        fn visit<T: Payload>(n: &Link<T>, seen: &mut BTreeSet<usize>) -> usize {
            let Some(n) = n else {
                return 0;
            };
            if !seen.insert(Arc::as_ptr(n) as usize) {
                return 0;
            }
            node_bytes::<T>()
                + match n.as_ref() {
                    Node::Leaf(v) => v.payload_bytes(),
                    Node::Branch(a, b) => visit(a, seen) + visit(b, seen),
                }
        }
        visit(&self.root, seen)
    }
}
#[derive(Clone)]
pub struct PersistentState {
    meta: State,
    registers: Trie<Value>,
    heap: Trie<Value>,
    output: Trie<Item>,
    register_len: u32,
    output_len: u32,
    dynamic_bytes: usize,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StoreError {
    Shape,
    Context,
    OutputPrefix,
    Limit,
}
/// Scalar fields of the next immutable machine root.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PatchMeta {
    pub pc: u32,
    pub step: u64,
    pub fuel: u64,
    pub status: Status,
}
#[derive(Default, Debug)]
pub struct Accounting {
    seen: BTreeSet<usize>,
    pub bytes: usize,
    pub unique_nodes: usize,
}
// Apply ordered effects to an owned, detached transaction state.
// Any failure discards that state and stops at the first failing effect.
fn patch_effects<S, T, E, F>(entry: S, effects: &[T], apply: F) -> Result<S, E>
where
    F: Fn(S, &T) -> Result<S, E>,
{
    let mut state = entry;
    let mut index = 0;
    while index < effects.len() {
        state = apply(state, &effects[index])?;
        index += 1;
    }
    Ok(state)
}

fn patch_metadata<T>(
    pc: &mut u32,
    step: &mut u64,
    fuel: &mut u64,
    status: &mut T,
    next: (u32, u64, u64, T),
) {
    *pc = next.0;
    *step = next.1;
    *fuel = next.2;
    *status = next.3;
}

impl PersistentState {
    fn stripped(s: &State) -> State {
        let mut m = s.clone();
        m.registers = Vec::new();
        m.heap = BTreeMap::new();
        m.output = Vec::new();
        m
    }
    pub fn from_state(s: &State) -> Result<Self, StoreError> {
        let register_len = u32::try_from(s.registers.len()).map_err(|_| StoreError::Shape)?;
        let output_len = u32::try_from(s.output.len()).map_err(|_| StoreError::Shape)?;
        let entries: Vec<_> = s.heap.iter().map(|(&key, value)| (key, value)).collect();
        Ok(Self {
            meta: Self::stripped(s),
            registers: Trie {
                root: trie_build_dense(&s.registers),
            },
            heap: Trie {
                root: trie_build_sparse(&entries),
            },
            output: Trie {
                root: trie_build_dense(&s.output),
            },
            register_len,
            output_len,
            dynamic_bytes: s.dynamic_bytes(),
        })
    }
    pub fn dynamic_bytes(&self) -> usize {
        self.dynamic_bytes
    }
    pub fn register(&self, i: u32) -> Option<Value> {
        self.registers.get(i)
    }
    pub fn heap_cell(&self, i: u32) -> Option<Value> {
        self.heap.get(i)
    }
    pub fn output_at(&self, i: u32) -> Option<Item> {
        self.output.get(i)
    }
    pub fn step(&self) -> u64 {
        self.meta.step
    }
    pub fn pc(&self) -> u32 {
        self.meta.pc
    }
    pub fn fuel(&self) -> u64 {
        self.meta.fuel
    }
    pub fn status(&self) -> Status {
        self.meta.status
    }
    pub fn cursor(&self) -> u64 {
        self.meta.cursor
    }
    pub fn output_len(&self) -> u32 {
        self.output_len
    }
    pub fn context(&self) -> ([u8; 32], [u8; 32]) {
        self.meta.context()
    }
    /// Low-level storage primitive. The caller must enforce program semantics.
    /// All mutations are confined to a detached root; failures leave self unchanged.
    pub fn patch(
        &self,
        writes: &[(Location, Value)],
        emitted: &[Item],
        heap_default: Value,
        heap_capacity: u32,
        meta: PatchMeta,
    ) -> Result<(Self, usize), StoreError> {
        if !patch_output_fits(self.output_len as usize, emitted.len(), MAX_OUTPUT) {
            return Err(StoreError::Limit);
        }
        let (next, bytes) = patch_effects(
            (self.clone(), size_of::<Self>()),
            writes,
            |(mut next, mut bytes), (loc, v)| {
                let loc = *loc;
                if !v.within_guest_limits() {
                    return Err(StoreError::Limit);
                }
                match loc {
                    Location::Register(i) => {
                        let old = next.register(i).ok_or(StoreError::Shape)?;
                        if old.ty() != v.ty() {
                            return Err(StoreError::Shape);
                        }
                        bytes += next.registers.patch_dense_cell(
                            &mut next.dynamic_bytes,
                            next.register_len,
                            i,
                            v.clone(),
                            old.dynamic_bytes(),
                        )?;
                    }
                    Location::Heap(i) => {
                        if i >= heap_capacity || v.ty() != heap_default.ty() {
                            return Err(StoreError::Shape);
                        }
                        let old = next.heap_cell(i).map_or(0, |x| x.dynamic_bytes());
                        let value = (v != &heap_default).then(|| v.clone());
                        bytes += next
                            .heap
                            .patch_cell(&mut next.dynamic_bytes, i, value, old)?;
                    }
                    Location::Cursor => {
                        let Value::U64(c) = v else {
                            return Err(StoreError::Shape);
                        };
                        next.meta.cursor = *c;
                    }
                }
                Ok((next, bytes))
            },
        )?;
        let (mut next, bytes) =
            patch_effects((next, bytes), emitted, |(mut next, mut bytes), item| {
                if !item.value.within_guest_limits() {
                    return Err(StoreError::Limit);
                }
                bytes += next.output.patch_dense_cell(
                    &mut next.dynamic_bytes,
                    next.output_len,
                    next.output_len,
                    item.clone(),
                    0,
                )?;
                next.output_len += 1;
                Ok((next, bytes))
            })?;
        if next.dynamic_bytes > 32 * 1024 * 1024 {
            return Err(StoreError::Limit);
        }
        patch_metadata(
            &mut next.meta.pc,
            &mut next.meta.step,
            &mut next.meta.fuel,
            &mut next.meta.status,
            (meta.pc, meta.step, meta.fuel, meta.status),
        );
        Ok((next, bytes))
    }
    pub fn materialize(&self) -> State {
        let mut s = self.meta.clone();
        s.registers = trie_materialize_dense(&self.registers.root, self.register_len);
        s.heap = trie_materialize_sparse(&self.heap.root);
        s.output = trie_materialize_dense(&self.output.root, self.output_len);
        s
    }
    pub fn derive(&self, next: &State) -> Result<(Self, usize), StoreError> {
        if self.meta.context() != next.context() {
            return Err(StoreError::Context);
        }
        if next.registers.len() != self.register_len as usize {
            return Err(StoreError::Shape);
        }
        let output_len = u32::try_from(next.output.len()).map_err(|_| StoreError::Shape)?;
        if output_len < self.output_len {
            return Err(StoreError::OutputPrefix);
        }
        for i in 0..self.output_len {
            if self.output_at(i) != next.output.get(i as usize).cloned() {
                return Err(StoreError::OutputPrefix);
            }
        }
        let mut r = self.clone();
        let mut bytes = size_of::<Self>();
        for (i, v) in next.registers.iter().enumerate() {
            bytes += r.registers.set(i as u32, Some(v.clone()));
        }
        self.heap.each(|i, _| {
            if !next.heap.contains_key(&i) {
                bytes += r.heap.set(i, None);
            }
        });
        for (&i, v) in &next.heap {
            bytes += r.heap.set(i, Some(v.clone()));
        }
        for i in self.output_len..output_len {
            bytes += r.output.set(i, Some(next.output[i as usize].clone()));
        }
        r.dynamic_bytes = next.dynamic_bytes();
        if r.dynamic_bytes > 32 * 1024 * 1024 {
            return Err(StoreError::Limit);
        }
        r.meta = Self::stripped(next);
        r.output_len = output_len;
        Ok((r, bytes))
    }
    /// Count shared allocations once over live roots. Logical bytes, not RSS.
    pub fn account(&self, a: &mut Accounting) {
        a.bytes += size_of::<Self>()
            + self.registers.account(&mut a.seen)
            + self.heap.account(&mut a.seen)
            + self.output.account(&mut a.seen);
        a.unique_nodes = a.seen.len();
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use janus_ir::assembly;
    use janus_ref::Machine;
    #[test]
    fn constructor_and_dense_patch_preserve_logical_views() {
        let mut root = trie_build_dense(&[10i32, 20, 30]);
        let retained = trie_clone_link(&root);
        let mut bytes = 0;
        assert!(trie_patch_dense(&mut root, &mut bytes, 3, 1, 21, 0, 0).is_some());
        assert!(trie_patch_dense(&mut root, &mut bytes, 3, 3, 40, 0, 0).is_some());
        assert!(trie_patch_dense(&mut root, &mut bytes, 4, 5, 50, 0, 0).is_none());
        assert_eq!(trie_materialize_dense(&root, 4), vec![10, 21, 30, 40]);
        assert_eq!(trie_materialize_dense(&retained, 3), vec![10, 20, 30]);
        let entries = [(u32::MAX, &10), (0, &20), (u32::MAX, &30)];
        let mut heap = trie_build_sparse(&entries);
        let old_heap = trie_clone_link(&heap);
        assert!(patch_cell(&mut heap, &mut bytes, 0, None, 0, 0).is_some());
        assert_eq!(
            trie_materialize_sparse(&heap),
            BTreeMap::from([(u32::MAX, 30)])
        );
        assert_eq!(
            trie_materialize_sparse(&old_heap),
            BTreeMap::from([(0, 20), (u32::MAX, 30)])
        );
    }

    #[test]
    fn checked_patch_preserves_root_and_accounting_on_error() {
        let mut root = None;
        let mut bytes = 0;
        assert!(patch_cell(&mut root, &mut bytes, 7, Some(11), 0, 3).is_some());
        assert_eq!(bytes, 3);
        let retained = trie_clone_link(&root);
        assert!(patch_cell(&mut root, &mut bytes, 7, Some(12), 4, 3).is_none());
        assert_eq!(bytes, 3);
        assert_eq!(trie_lookup(&root, 7, 0), Some(&11));
        assert!(patch_cell(&mut root, &mut bytes, 7, None, 3, 0).is_some());
        assert_eq!(bytes, 0);
        assert_eq!(trie_lookup(&root, 7, 0), None);
        assert_eq!(trie_lookup(&retained, 7, 0), Some(&11));
    }

    #[test]
    fn retained_roots_and_full_width_keys() {
        let mut trie = Trie::default();
        for (i, key) in [0, 1, 0x7fff_ffff, 0x8000_0000, u32::MAX]
            .into_iter()
            .enumerate()
        {
            trie.set(key, Some(i as i32));
        }
        let original = trie.clone();
        let original_right = match original.root.as_deref() {
            Some(Node::Branch(_, right)) => right.clone().unwrap(),
            _ => panic!("missing original root"),
        };
        trie.set(0, Some(99));
        trie.set(1, None);
        let updated_right = match trie.root.as_deref() {
            Some(Node::Branch(_, right)) => right.clone().unwrap(),
            _ => panic!("missing updated root"),
        };
        assert!(Arc::ptr_eq(&original_right, &updated_right));
        assert_eq!(original.get(0), Some(0));
        assert_eq!(original.get(1), Some(1));
        assert_eq!(trie.get(0), Some(99));
        assert_eq!(trie.get(1), None);
        for key in [0x7fff_ffff, 0x8000_0000, u32::MAX] {
            assert_eq!(trie.get(key), original.get(key));
        }
        for key in [0, 0x7fff_ffff, 0x8000_0000, u32::MAX] {
            trie.set(key, None);
        }
        assert!(trie.root.is_none());
        assert_eq!(original.get(u32::MAX), Some(4));
    }

    #[test]
    fn sparse_trie_matches_ordered_map() {
        let mut t = Trie::default();
        let mut oracle = BTreeMap::new();
        let mut seed = 12u64;
        for i in 0..4000 {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            let k = (seed >> 32) as u32 % 1024;
            if i % 3 == 0 {
                t.set(k, None);
                oracle.remove(&k);
            } else {
                t.set(k, Some(i));
                oracle.insert(k, i);
            }
            assert_eq!(t.get(k), oracle.get(&k).copied());
            if i % 50 == 0 {
                let mut m = BTreeMap::new();
                t.each(|k, v| {
                    m.insert(k, v);
                });
                assert_eq!(m, oracle);
            }
        }
    }
    #[test]
    fn sharing_and_output_prefix() {
        let m = Machine::new(
            assembly::compile(".reg a i64\n.heap i64 8 0\n.channel x i64\nemit x, a\nhalt")
                .unwrap(),
            vec![],
        )
        .unwrap();
        let s = m.initial(None, BTreeMap::new(), 3).unwrap();
        let p = PersistentState::from_state(&s).unwrap();
        let next = m.step(&s).unwrap().0;
        let (q, _) = p.derive(&next).unwrap();
        assert_eq!(q.materialize(), next);
        assert_eq!(p.materialize(), s);
        let mut a = Accounting::default();
        p.account(&mut a);
        q.account(&mut a);
        let mut x = Accounting::default();
        p.account(&mut x);
        let mut y = Accounting::default();
        q.account(&mut y);
        assert!(a.bytes < x.bytes + y.bytes);
        assert!(matches!(q.derive(&s), Err(StoreError::OutputPrefix)));
    }
}
