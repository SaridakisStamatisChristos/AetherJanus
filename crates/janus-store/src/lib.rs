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
impl<T: Copy + Eq> Trie<T> {
    fn get(&self, key: u32) -> Option<T> {
        let mut n = self.root.as_deref();
        for bit in (0..32).rev() {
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
            Node::Leaf(v) => Some(*v),
            Node::Branch(..) => None,
        }
    }
    fn set(&mut self, key: u32, value: Option<T>) -> usize {
        if self.get(key) == value {
            return 0;
        }
        fn change<T: Copy>(
            old: &Link<T>,
            key: u32,
            value: Option<T>,
            depth: u32,
            allocated: &mut usize,
        ) -> Link<T> {
            if depth == 32 {
                return value.map(|v| {
                    *allocated += 1;
                    Arc::new(Node::Leaf(v))
                });
            }
            let (mut a, mut b) = match old.as_deref() {
                Some(Node::Branch(a, b)) => (a.clone(), b.clone()),
                _ => (None, None),
            };
            if key & (1 << (31 - depth)) == 0 {
                a = change(&a, key, value, depth + 1, allocated);
            } else {
                b = change(&b, key, value, depth + 1, allocated);
            }
            if a.is_none() && b.is_none() {
                None
            } else {
                *allocated += 1;
                Some(Arc::new(Node::Branch(a, b)))
            }
        }
        let mut allocated = 0;
        self.root = change(&self.root, key, value, 0, &mut allocated);
        allocated * node_bytes::<T>()
    }
    fn each(&self, mut f: impl FnMut(u32, T)) {
        fn visit<T: Copy>(n: &Link<T>, key: u32, depth: u32, f: &mut impl FnMut(u32, T)) {
            match n.as_deref() {
                None => {}
                Some(Node::Leaf(v)) => f(key, *v),
                Some(Node::Branch(a, b)) => {
                    visit(a, key, depth + 1, f);
                    visit(b, key | (1 << (31 - depth)), depth + 1, f);
                }
            }
        }
        visit(&self.root, 0, 0, &mut f);
    }
    fn account(&self, seen: &mut BTreeSet<usize>) -> usize {
        fn visit<T>(n: &Link<T>, seen: &mut BTreeSet<usize>) -> usize {
            let Some(n) = n else {
                return 0;
            };
            if !seen.insert(Arc::as_ptr(n) as usize) {
                return 0;
            }
            node_bytes::<T>()
                + match n.as_ref() {
                    Node::Leaf(_) => 0,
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
        };
        for (i, &v) in s.registers.iter().enumerate() {
            r.registers.set(i as u32, Some(v));
        }
        for (&i, &v) in &s.heap {
            r.heap.set(i, Some(v));
        }
        for (i, &v) in s.output.iter().enumerate() {
            r.output.set(i as u32, Some(v));
        }
        Ok(r)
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
        for &(loc, v) in writes {
            match loc {
                Location::Register(i) => {
                    if next.register(i).map(Value::ty) != Some(v.ty()) {
                        return Err(StoreError::Shape);
                    }
                    bytes += next.registers.set(i, Some(v));
                }
                Location::Heap(i) => {
                    if i >= heap_capacity || v.ty() != heap_default.ty() {
                        return Err(StoreError::Shape);
                    }
                    bytes += next.heap.set(i, (v != heap_default).then_some(v));
                }
                Location::Cursor => {
                    let Value::U64(c) = v else {
                        return Err(StoreError::Shape);
                    };
                    next.meta.cursor = c;
                }
            }
        }
        for &item in emitted {
            bytes += next.output.set(next.output_len, Some(item));
            next.output_len += 1;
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
            if self.output_at(i) != next.output.get(i as usize).copied() {
                return Err(StoreError::OutputPrefix);
            }
        }
        let mut r = self.clone();
        let mut bytes = size_of::<Self>();
        for (i, &v) in next.registers.iter().enumerate() {
            bytes += r.registers.set(i as u32, Some(v));
        }
        self.heap.each(|i, _| {
            if !next.heap.contains_key(&i) {
                bytes += r.heap.set(i, None);
            }
        });
        for (&i, &v) in &next.heap {
            bytes += r.heap.set(i, Some(v));
        }
        for i in self.output_len..output_len {
            bytes += r.output.set(i, Some(next.output[i as usize]));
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
