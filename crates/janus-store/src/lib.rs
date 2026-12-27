#![forbid(unsafe_code)]
//! Persistent machine states built from immutable, path-copying radix tries.
//!
//! [`PersistentState`] stores registers, the sparse heap and the append-only
//! output in binary `Arc` tries. A trie is only as deep as its largest key
//! needs (3 levels for 7 registers) and grows on demand. Updating one key
//! copies at most one root-to-leaf path and shares everything else,
//! so many branches of one execution cost little more than their differences.
//! Nodes are never mutated after construction, so earlier roots stay valid.
//!
//! [`PersistentState::patch`] applies a step's writes and outputs to a new
//! root, [`PersistentState::derive`] builds a successor from a full `State`,
//! and [`PersistentState::materialize`] converts back. Heap cells equal to the
//! default value are not stored. This is a storage layer: callers must enforce
//! guest semantics, and [`PersistentState::account`] reports logical bytes with
//! shared nodes counted once, not process memory.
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
/// A binary radix trie that is only as deep as its largest key so far needs.
#[derive(Clone)]
struct Trie<T> {
    root: Link<T>,
    /// Key bits addressable by `root`. Grows on demand and never shrinks.
    depth: u32,
}
impl<T> Default for Trie<T> {
    fn default() -> Self {
        Self {
            root: None,
            depth: 0,
        }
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
impl<T: Clone + Eq + Payload> Trie<T> {
    fn in_range(&self, key: u32) -> bool {
        u64::from(key) >> self.depth == 0
    }
    fn get(&self, key: u32) -> Option<T> {
        self.peek(key).cloned()
    }
    fn peek(&self, key: u32) -> Option<&T> {
        if !self.in_range(key) {
            return None;
        }
        let mut n = self.root.as_deref();
        for bit in (0..self.depth).rev() {
            n = match n? {
                Node::Branch(a, b) => {
                    if key & (1 << bit) == 0 {
                        a.as_deref()
                    } else {
                        b.as_deref()
                    }
                }
                Node::Leaf(_) => return None,
            };
        }
        match n? {
            Node::Leaf(v) => Some(v),
            Node::Branch(..) => None,
        }
    }
    /// Returns the logical bytes allocated.
    fn set(&mut self, key: u32, value: Option<T>) -> usize {
        if self.peek(key) == value.as_ref() {
            return 0;
        }
        let mut allocated = 0;
        // Existing keys have zeros in the new high bits, so the old root
        // becomes the low child of each added level and stays shared.
        while !self.in_range(key) {
            if let Some(low) = self.root.take() {
                self.root = Some(Arc::new(Node::Branch(Some(low), None)));
                allocated += 1;
            }
            self.depth += 1;
        }
        fn change<T: Clone>(
            old: &Link<T>,
            key: u32,
            value: Option<T>,
            level: u32,
            allocated: &mut usize,
        ) -> Link<T> {
            if level == 0 {
                return value.map(|v| {
                    *allocated += 1;
                    Arc::new(Node::Leaf(v))
                });
            }
            let (mut a, mut b) = match old.as_deref() {
                Some(Node::Branch(a, b)) => (a.clone(), b.clone()),
                _ => (None, None),
            };
            if key & (1 << (level - 1)) == 0 {
                a = change(&a, key, value, level - 1, allocated);
            } else {
                b = change(&b, key, value, level - 1, allocated);
            }
            if a.is_none() && b.is_none() {
                None
            } else {
                *allocated += 1;
                Some(Arc::new(Node::Branch(a, b)))
            }
        }
        let payload = value.as_ref().map_or(0, Payload::payload_bytes);
        self.root = change(&self.root, key, value, self.depth, &mut allocated);
        allocated * node_bytes::<T>() + payload
    }
    fn each(&self, mut f: impl FnMut(u32, T)) {
        fn visit<T: Clone>(n: &Link<T>, key: u32, level: u32, f: &mut impl FnMut(u32, T)) {
            match n.as_deref() {
                None => {}
                Some(Node::Leaf(v)) => f(key, v.clone()),
                Some(Node::Branch(a, b)) => {
                    visit(a, key, level - 1, f);
                    visit(b, key | (1 << (level - 1)), level - 1, f);
                }
            }
        }
        visit(&self.root, 0, self.depth, &mut f);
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
        let mut r = Self {
            meta: Self::stripped(s),
            registers: Trie::default(),
            heap: Trie::default(),
            output: Trie::default(),
            register_len,
            output_len,
            dynamic_bytes: s.dynamic_bytes(),
        };
        for (i, v) in s.registers.iter().enumerate() {
            r.registers.set(i as u32, Some(v.clone()));
        }
        for (&i, v) in &s.heap {
            r.heap.set(i, Some(v.clone()));
        }
        for (i, v) in s.output.iter().enumerate() {
            r.output.set(i as u32, Some(v.clone()));
        }
        Ok(r)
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
        if self.output_len as usize + emitted.len() > MAX_OUTPUT {
            return Err(StoreError::Limit);
        }
        let mut next = self.clone();
        let mut bytes = size_of::<Self>();
        for (loc, v) in writes {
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
                    next.dynamic_bytes =
                        next.dynamic_bytes - old.dynamic_bytes() + v.dynamic_bytes();
                    bytes += next.registers.set(i, Some(v.clone()));
                }
                Location::Heap(i) => {
                    if i >= heap_capacity || v.ty() != heap_default.ty() {
                        return Err(StoreError::Shape);
                    }
                    let old = next.heap_cell(i).map_or(0, |x| x.dynamic_bytes());
                    let value = (v != &heap_default).then(|| v.clone());
                    next.dynamic_bytes =
                        next.dynamic_bytes - old + value.as_ref().map_or(0, Value::dynamic_bytes);
                    bytes += next.heap.set(i, value);
                }
                Location::Cursor => {
                    let Value::U64(c) = v else {
                        return Err(StoreError::Shape);
                    };
                    next.meta.cursor = *c;
                }
            }
        }
        for item in emitted {
            if !item.value.within_guest_limits() {
                return Err(StoreError::Limit);
            }
            next.dynamic_bytes += item.value.dynamic_bytes();
            bytes += next.output.set(next.output_len, Some(item.clone()));
            next.output_len += 1;
        }
        if next.dynamic_bytes > 32 * 1024 * 1024 {
            return Err(StoreError::Limit);
        }
        next.meta.pc = meta.pc;
        next.meta.step = meta.step;
        next.meta.fuel = meta.fuel;
        next.meta.status = meta.status;
        Ok((next, bytes))
    }
    pub fn materialize(&self) -> State {
        let mut s = self.meta.clone();
        s.registers.reserve(self.register_len as usize);
        s.output.reserve(self.output_len as usize);
        self.registers.each(|_, v| s.registers.push(v));
        self.heap.each(|i, v| {
            s.heap.insert(i, v);
        });
        self.output.each(|_, v| s.output.push(v));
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
    fn growth_keeps_old_roots_and_every_key() {
        let mut keys = vec![
            0,
            1,
            2,
            3,
            4,
            7,
            8,
            1 << 20,
            (1 << 31) - 1,
            1 << 31,
            u32::MAX,
        ];
        // Growing from small to large, from large to small, and past a deletion.
        for reversed in [false, true] {
            if reversed {
                keys.reverse();
            }
            let mut t = Trie::default();
            let mut old = Vec::new();
            for (n, &k) in keys.iter().enumerate() {
                assert!(t.set(k, Some(n as i32)) > 0);
                assert_eq!(t.set(k, Some(n as i32)), 0);
                old.push(t.clone());
            }
            assert_eq!(t.depth, 32);
            for (n, t) in old.iter().enumerate() {
                for (m, &k) in keys.iter().enumerate() {
                    assert_eq!(t.get(k), (m <= n).then_some(m as i32));
                }
            }
            let mut seen = Vec::new();
            t.each(|k, _| seen.push(k));
            assert!(seen.is_sorted() && seen.len() == keys.len());
            for &k in &keys {
                t.set(k, None);
            }
            assert!(t.root.is_none());
            assert_eq!(t.set(u32::MAX, None), 0);
        }
        let mut small = Trie::default();
        small.set(6, Some(1));
        assert_eq!((small.depth, small.get(14)), (3, None));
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
