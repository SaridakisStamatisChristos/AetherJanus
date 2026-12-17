import Lean

namespace Janus

abbrev Cell := Nat
abbrev Mem := Cell → Nat

structure Effect where
  reads : Cell → Prop
  writes : Cell → Option Nat

def agree (p : Cell → Prop) (s t : Mem) : Prop :=
  ∀ c, p c → s c = t c

def applyEffect (e : Effect) (s : Mem) : Mem :=
  fun c => (e.writes c).getD (s c)

def footprint : List Effect → Cell → Prop
  | [], _ => False
  | e :: es, c => e.reads c ∨ (e.writes c = none ∧ footprint es c)

def touched : List Effect → Cell → Prop
  | [], _ => False
  | e :: es, c => e.writes c ≠ none ∨ touched es c

def replay : List Effect → Mem → Mem
  | [], s => s
  | e :: es, s => replay es (applyEffect e s)

theorem effect_agreement (e : Effect) (p : Cell → Prop) (s t : Mem)
    (h : ∀ c, p c → e.writes c = none → s c = t c) :
    agree p (applyEffect e s) (applyEffect e t) := by
  intro c hc
  unfold applyEffect
  cases hw : e.writes c with
  | none => simp [hw, h c hc hw]
  | some v => simp [hw]

theorem suffix_agreement (e : Effect) (es : List Effect) (s t : Mem)
    (h : agree (footprint (e :: es)) s t) :
    agree (footprint es) (applyEffect e s) (applyEffect e t) := by
  apply effect_agreement
  intro c hc hw
  exact h c (Or.inr ⟨hw, hc⟩)

theorem initial_reads (e : Effect) (es : List Effect) (s t : Mem)
    (h : agree (footprint (e :: es)) s t) : agree e.reads s t := by
  intro c hc
  exact h c (Or.inl hc)

-- The concrete dispatch must establish this locality premise.
-- It is a property of the transition relation, not an axiom about Rust.
def Local (step : Mem → Effect → Prop) : Prop :=
  ∀ s t e, step s e → agree e.reads s t → step t e

def validTrace (step : Mem → Effect → Prop) : List Effect → Mem → Prop
  | [], _ => True
  | e :: es, s => step s e ∧ validTrace step es (applyEffect e s)

theorem footprint_substitution (step : Mem → Effect → Prop)
    (locality : Local step) (es : List Effect) (s t : Mem)
    (h : agree (footprint es) s t) (v : validTrace step es s) :
    validTrace step es t := by
  induction es generalizing s t with
  | nil => exact True.intro
  | cons e es ih =>
    change step s e ∧ validTrace step es (applyEffect e s) at v
    change step t e ∧ validTrace step es (applyEffect e t)
    exact ⟨locality s t e v.1 (initial_reads e es s t h),
      ih (applyEffect e s) (applyEffect e t) (suffix_agreement e es s t h) v.2⟩

theorem untouched_preserved (es : List Effect) (s : Mem) (c : Cell)
    (h : ¬ touched es c) : replay es s c = s c := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    have hn : e.writes c = none := by
      cases hw : e.writes c with
      | none => rfl
      | some v =>
        exfalso
        apply h
        exact Or.inl (by simp [hw])
    have ht : ¬ touched es c := by
      intro ht
      exact h (Or.inr ht)
    change replay es (applyEffect e s) c = s c
    rw [ih (applyEffect e s) ht]
    simp [applyEffect, hn]

theorem touched_same_value (es : List Effect) (s t : Mem) (c : Cell)
    (h : touched es c) : replay es s c = replay es t c := by
  induction es generalizing s t with
  | nil => exact False.elim h
  | cons e es ih =>
    change e.writes c ≠ none ∨ touched es c at h
    change replay es (applyEffect e s) c = replay es (applyEffect e t) c
    by_cases ht : touched es c
    · exact ih (applyEffect e s) (applyEffect e t) ht
    · rw [untouched_preserved es (applyEffect e s) c ht,
          untouched_preserved es (applyEffect e t) c ht]
      cases hw : e.writes c with
      | none => exact False.elim (h.elim (fun h => h hw) ht)
      | some v => simp [applyEffect, hw]

-- Final relative patch corresponds to expanding all fixed effects.
def finalPatch (es : List Effect) (recorded target : Mem)
    [DecidablePred (touched es)] : Mem :=
  fun c => if touched es c then replay es recorded c else target c

theorem final_patch_correspondence (es : List Effect) (s t : Mem)
    [DecidablePred (touched es)] : finalPatch es s t = replay es t := by
  funext c
  unfold finalPatch
  split
  · rename_i h
    exact touched_same_value es s t c h
  · rename_i h
    exact (untouched_preserved es t c h).symm

-- Persistent functional update: each fork is independent of the other.
theorem branch_isolation (s : Mem) (a b : List Effect) :
    (replay a s, replay b s).2 = replay b s := rfl

-- Mixed-radix child intervals are disjoint, cover the parent, and have a
-- canonical first rank. This is the numerical core of prefix coverage.
def covers (base span rank : Nat) : Prop :=
  base ≤ rank ∧ rank < base + span

theorem adjacent_partition (base a b rank : Nat) :
    covers base (a+b) rank ↔ covers base a rank ∨ covers (base+a) b rank := by
  unfold covers
  omega

theorem adjacent_disjoint (base a b rank : Nat) :
    ¬ (covers base a rank ∧ covers (base+a) b rank) := by
  unfold covers
  omega

def keyLE (a b : Nat × Nat) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

-- A complete checked coverage ledger must exclude every strictly better
-- feasible assignment. This theorem isolates the search-soundness obligation.
theorem finite_search_sound (feasible : Nat → Prop)
    (key : Nat → Nat × Nat) (card witness : Nat)
    (hw : witness < card) (hf : feasible witness)
    (checked : ∀ i, i < card → ¬ feasible i ∨ keyLE (key witness) (key i)) :
    witness < card ∧ feasible witness ∧
      ∀ i, i < card → feasible i → keyLE (key witness) (key i) := by
  refine ⟨hw, hf, ?_⟩
  intro i hi hfi
  exact (checked i hi).elim (fun no => False.elim (no hfi)) id

#print axioms footprint_substitution
#print axioms final_patch_correspondence
#print axioms adjacent_partition
#print axioms finite_search_sound

-- Concrete executable register-effect fragment. This is intentionally a small
-- natural-number model, not the complete fixed-width Rust guest semantics.
inductive Op where
  | nop
  | set (dst value : Nat)
  | mov (dst src : Nat)
  | add (dst lhs rhs : Nat)
  | branch (dst cond yes no : Nat)
  | halt (statusCell : Nat)
  deriving DecidableEq

def Op.reads : Op → Cell → Prop
  | .nop, _ => False
  | .set _ _, _ => False
  | .mov _ src, c => c = src
  | .add _ lhs rhs, c => c = lhs ∨ c = rhs
  | .branch _ cond _ _, c => c = cond
  | .halt _, _ => False

def writeAt (dst value : Nat) : Cell → Option Nat :=
  fun c => if c = dst then some value else none

def Op.writes : Op → Mem → Cell → Option Nat
  | .nop, _ => fun _ => none
  | .set dst v, _ => writeAt dst v
  | .mov dst src, s => writeAt dst (s src)
  | .add dst lhs rhs, s => writeAt dst (s lhs + s rhs)
  | .branch dst cond yes no, s => writeAt dst (if s cond = 0 then no else yes)
  | .halt dst, _ => writeAt dst 1

theorem concrete_writes_local (op : Op) (s t : Mem)
    (h : agree op.reads s t) : op.writes s = op.writes t := by
  cases op with
  | nop => rfl
  | set dst v => rfl
  | halt dst => rfl
  | mov dst src =>
    have hv : s src = t src := h src rfl
    simp [Op.writes, hv]
  | add dst lhs rhs =>
    have hl : s lhs = t lhs := h lhs (Or.inl rfl)
    have hr : s rhs = t rhs := h rhs (Or.inr rfl)
    simp [Op.writes, hl, hr]
  | branch dst cond yes no =>
    have hv : s cond = t cond := h cond rfl
    simp [Op.writes, hv]

-- Instruction selection is explicitly a read dependency as well.
def dispatch (program : Nat → Op) (pcCell : Cell) (s : Mem) : Effect :=
  let op := program (s pcCell)
  ⟨fun c => c = pcCell ∨ op.reads c, op.writes s⟩

def concreteStep (program : Nat → Op) (pcCell : Cell) (s : Mem) (e : Effect) : Prop :=
  e = dispatch program pcCell s

theorem dispatch_local (program : Nat → Op) (pcCell : Cell) (s t : Mem)
    (h : agree (dispatch program pcCell s).reads s t) :
    dispatch program pcCell s = dispatch program pcCell t := by
  have hp : s pcCell = t pcCell := h pcCell (Or.inl rfl)
  have hr : agree (program (s pcCell)).reads s t := by
    intro c hc
    exact h c (Or.inr hc)
  have hw := concrete_writes_local (program (s pcCell)) s t hr
  simp only [dispatch, ← hp, hw]

theorem concrete_locality (program : Nat → Op) (pcCell : Cell) :
    Local (concreteStep program pcCell) := by
  intro s t e hs h
  change e = dispatch program pcCell s at hs
  subst e
  exact dispatch_local program pcCell s t h

theorem concrete_determinism (program : Nat → Op) (pcCell : Cell)
    (s : Mem) (e f : Effect)
    (he : concreteStep program pcCell s e)
    (hf : concreteStep program pcCell s f) : e = f :=
  he.trans hf.symm

theorem concrete_progress (program : Nat → Op) (pcCell : Cell) (s : Mem) :
    ∃ e, concreteStep program pcCell s e :=
  ⟨dispatch program pcCell s, rfl⟩

theorem concrete_trace_reuse (program : Nat → Op) (pcCell : Cell)
    (es : List Effect) (s t : Mem)
    (h : agree (footprint es) s t)
    (v : validTrace (concreteStep program pcCell) es s) :
    validTrace (concreteStep program pcCell) es t :=
  footprint_substitution (concreteStep program pcCell)
    (concrete_locality program pcCell) es s t h v

#print axioms concrete_trace_reuse
#print axioms concrete_determinism
#print axioms concrete_progress


end Janus

/- Opcode-level simulation. Arithmetic is a shared parameter, including faults.
   The domain is decoded operands and owned roots. The persistent representation
   below is an executable overlay, independent of the Rust Arc layout. -/
namespace Janus.Simulation

inductive Val where
  | word (n : Nat)
  | flag (b : Bool)
  | data (tag payload : Nat)
  deriving DecidableEq

inductive Loc where
  | reg (n : Nat)
  | heap (n : Nat)
  | cursor
  deriving DecidableEq

inductive Status where
  | running | halted | assertion | exhausted | address | emptyTape | mismatch
  | arithmetic (code : Nat)
  deriving DecidableEq

inductive Err where
  | limit | terminal | invariant
  deriving DecidableEq

abbrev Write := Loc × Val
abbrev Item := Nat × Val
abbrev Memory := Loc → Option Val

structure Layout where
  capacity : Nat
  defaultVal : Val
  kind : Val → Nat
  fits : Val → Bool
  outputLimit : Nat
  tape : Nat → Option Item
  channelType : Nat → Nat

def check (l : Layout) (m : Memory) (w : Write) : Except Err (Option Val) :=
  if !l.fits w.2 then .error .limit else
  match w.1 with
  | .reg i =>
    match m (.reg i) with
    | none => .error .invariant
    | some old => if l.kind old = l.kind w.2 then .ok (some w.2) else .error .invariant
  | .heap i =>
    if i < l.capacity ∧ l.kind w.2 = l.kind l.defaultVal then
      .ok (if w.2 = l.defaultVal then none else some w.2)
    else .error .invariant
  | .cursor =>
    match w.2 with
    | .word n => .ok (some (.word n))
    | _ => .error .invariant

structure Store where
  base : Memory
  log : List (Loc × Option Val)
  revOutput : List Item

def lookup (base : Memory) : List (Loc × Option Val) → Memory
  | [] => base
  | (key, v) :: xs => fun k => if k = key then v else lookup base xs k

structure Flat where
  mem : Memory
  output : List Item

def view (s : Store) : Flat := ⟨lookup s.base s.log, s.revOutput.reverse⟩

def update (l : Layout) (s : Flat) (w : Write) : Except Err Flat :=
  match check l s.mem w with
  | .error e => .error e
  | .ok v => .ok { s with mem := fun k => if k = w.1 then v else s.mem k }

def push (l : Layout) (s : Store) (w : Write) : Except Err Store :=
  match check l (lookup s.base s.log) w with
  | .error e => .error e
  | .ok v => .ok { s with log := (w.1, v) :: s.log }

def project {α β : Type} (f : α → β) : Except Err α → Except Err β
  | .error e => .error e
  | .ok a => .ok (f a)

theorem write_callback (l : Layout) (s : Store) (w : Write) :
    project view (push l s w) = update l (view s) w := by
  unfold push update view
  cases check l (lookup s.base s.log) w <;> rfl

def emitFlat (l : Layout) (s : Flat) (i : Item) : Except Err Flat :=
  if l.fits i.2 then .ok {s with output := s.output ++ [i]} else .error .limit

def emitStore (l : Layout) (s : Store) (i : Item) : Except Err Store :=
  if l.fits i.2 then .ok {s with revOutput := i :: s.revOutput} else .error .limit

theorem output_callback (l : Layout) (s : Store) (i : Item) :
    project view (emitStore l s i) = emitFlat l (view s) i := by
  simp only [emitStore, emitFlat]
  split <;> simp [project, view]

def walk {α β : Type} (f : α → β → Except Err α) :
    Except Err α → List β → Except Err α
  | s, [] => s
  | .error e, _ :: _ => .error e
  | .ok s, x :: xs => walk f (f s x) xs

theorem walk_map {α β γ : Type} (v : α → β)
    (f : α → γ → Except Err α) (g : β → γ → Except Err β)
    (h : ∀ s x, project v (f s x) = g (v s) x)
    (s : Except Err α) (xs : List γ) :
    project v (walk f s xs) = walk g (project v s) xs := by
  induction xs generalizing s with
  | nil => cases s <;> rfl
  | cons x xs ih =>
    cases s with
    | error => rfl
    | ok a => exact (ih (f a x)).trans (congrArg (fun z => walk g z xs) (h a x))

def patch (l : Layout) (s : Store) (ws : List Write) (os : List Item) :=
  if s.revOutput.length + os.length > l.outputLimit then Except.error Err.limit
  else walk (emitStore l) (walk (push l) (.ok s) ws) os

def direct (l : Layout) (s : Flat) (ws : List Write) (os : List Item) :=
  if s.output.length + os.length > l.outputLimit then Except.error Err.limit
  else walk (emitFlat l) (walk (update l) (.ok s) ws) os

theorem patch_refinement (l : Layout) (s : Store) (ws : List Write) (os : List Item) :
    project view (patch l s ws os) = direct l (view s) ws os := by
  have len : (view s).output.length = s.revOutput.length := List.length_reverse
  unfold patch direct
  rw [len]
  split
  · rfl
  · rw [walk_map view _ _ (output_callback l), walk_map view _ _ (write_callback l)]
    rfl

inductive Bin where
  | add | sub | mul | div | rem | band | bor | xor | shl | shr
  | eq | ne | lt | le | gt | ge

inductive Un where
  | neg | bnot

inductive Ins where
  | nop
  | const (d : Nat) (v : Val)
  | mov (d a : Nat)
  | binary (op : Bin) (d a b : Nat)
  | unary (op : Un) (d a : Nat)
  | select (d c a b : Nat)
  | load (d i : Nat)
  | store (i a : Nat)
  | read (d ch : Nat)
  | emit (ch a : Nat)
  | jmp (target : Nat)
  | br (c yes no : Nat)
  | assertion (c : Nat)
  | halt

structure Env extends Layout where
  code : Nat → Ins
  binary : Bin → Val → Val → Except Nat Val
  unary : Un → Val → Except Nat Val
  bytes : Flat → Nat

structure Meta where
  pc : Nat
  step : Nat
  fuel : Nat
  status : Status

structure Event where
  pc : Nat
  reads : List Write
  writes : List Write
  emitted : Option Item
  status : Status

structure Template where
  event : Event
  nextPC : Nat

def reg (s : Flat) (i : Nat) : Val := (s.mem (.reg i)).getD (.word 0)
def word : Val → Nat | .word n => n | _ => 0
def flag : Val → Bool | .flag b => b | _ => false
def obs (s : Flat) (i : Nat) : Write := (.reg i, reg s i)

def plan (m : Meta) (rs ws : List Write) (o : Option Item) (pc : Nat) (q : Status) :
    Template := ⟨⟨m.pc, rs, ws, o, q⟩, if q = .running then pc else m.pc⟩

def scalar (m : Meta) (rs : List Write) (d : Nat) (r : Except Nat Val) : Template :=
  match r with
  | .error f => plan m rs [] none (m.pc+1) (.arithmetic f)
  | .ok v => plan m rs [(.reg d,v)] none (m.pc+1) .running

def evaluate (p : Env) (s : Flat) (m : Meta) : Ins → Template
  | .nop => plan m [] [] none (m.pc+1) .running
  | .const d v => plan m [] [(.reg d,v)] none (m.pc+1) .running
  | .mov d a => plan m [obs s a] [(.reg d,reg s a)] none (m.pc+1) .running
  | .binary op d a b => scalar m [obs s a,obs s b] d (p.binary op (reg s a) (reg s b))
  | .unary op d a => scalar m [obs s a] d (p.unary op (reg s a))
  | .select d c a b =>
    plan m [obs s c,obs s a,obs s b] [(.reg d,if flag (reg s c) then reg s a else reg s b)]
      none (m.pc+1) .running
  | .load d i =>
    let k := word (reg s i)
    if k < p.capacity then
      let v := (s.mem (.heap k)).getD p.defaultVal
      plan m [obs s i,(.heap k,v)] [(.reg d,v)] none (m.pc+1) .running
    else plan m [obs s i] [] none (m.pc+1) .address
  | .store i a =>
    let k := word (reg s i)
    if k < p.capacity then
      plan m [obs s i,obs s a] [(.heap k,reg s a)] none (m.pc+1) .running
    else plan m [obs s i,obs s a] [] none (m.pc+1) .address
  | .read d ch =>
    let k := word ((s.mem .cursor).getD (.word 0))
    let rs : List Write := [(.cursor,.word k)]
    match p.tape k with
    | none => plan m rs [] none (m.pc+1) .emptyTape
    | some (c,v) =>
      if c = ch ∧ p.kind v = p.channelType ch then
        plan m rs [(.reg d,v),(.cursor,.word (k+1))] none (m.pc+1) .running
      else plan m rs [] none (m.pc+1) .mismatch
  | .emit ch a => plan m [obs s a] [] (some (ch,reg s a)) (m.pc+1) .running
  | .jmp target => plan m [] [] none target .running
  | .br c yes no => plan m [obs s c] [] none (if flag (reg s c) then yes else no) .running
  | .assertion c =>
    plan m [obs s c] [] none (m.pc+1) (if flag (reg s c) then .running else .assertion)
  | .halt => plan m [] [] none (m.pc+1) .halted

abbrev Root := Store × Meta
abbrev State := Flat × Meta
def snapshot (r : Root) : State := (view r.1,r.2)
def observe (r : Root × Event) : State × Event := (snapshot r.1,r.2)

def finish (m : Meta) (t : Template) : Meta :=
  let fuel := m.fuel - 1
  let status := if t.event.status = .running ∧ fuel = 0 then Status.exhausted else t.event.status
  ⟨t.nextPC,m.step+1,fuel,status⟩

def applyVM (p : Env) (r : Root) (t : Template) : Except Err (Root × Event) :=
  if r.2.step ≥ 2^64-1 then .error .limit else
  match patch p.toLayout r.1 t.event.writes t.event.emitted.toList with
  | .error e => .error e
  | .ok s =>
    if p.bytes (view s) > 33554432 then .error .limit else
    let m := finish r.2 t
    .ok ((s,m),{t.event with status := m.status})

def commitRef (p : Env) (s : State) (rs ws : List Write) (o : Option Item)
    (pc : Nat) (q : Status) : Except Err (State × Event) :=
  if s.2.step ≥ 2^64-1 then .error .limit else
  match direct p.toLayout s.1 ws o.toList with
  | .error e => .error e
  | .ok a =>
    if p.bytes a > 33554432 then .error .limit else
    let status := if q = .running ∧ s.2.fuel - 1 = 0 then Status.exhausted else q
    let m : Meta := ⟨if q = .running then pc else s.2.pc,s.2.step+1,s.2.fuel-1,status⟩
    .ok ((a,m),⟨s.2.pc,rs,ws,o,status⟩)

theorem commit_eq (p : Env) (r : Root) (rs ws : List Write) (o : Option Item)
    (pc : Nat) (q : Status) :
    project observe (applyVM p r (plan r.2 rs ws o pc q)) =
    commitRef p (snapshot r) rs ws o pc q := by
  simp only [applyVM, commitRef, snapshot, plan, ← patch_refinement]
  split
  · rfl
  · cases patch p.toLayout r.1 ws o.toList with
    | error => rfl
    | ok a =>
      by_cases h : p.bytes (view a) > 33554432 <;>
        simp [h, project, observe, snapshot, finish]

def refScalar (p : Env) (s : State) (rs : List Write) (d : Nat)
    (x : Except Nat Val) : Except Err (State × Event) :=
  match x with
  | .ok v => commitRef p s rs [(.reg d,v)] none (s.2.pc+1) .running
  | .error e => commitRef p s rs [] none (s.2.pc+1) (.arithmetic e)

theorem scalar_eq (p : Env) (r : Root) (rs : List Write) (d : Nat) (x : Except Nat Val) :
    project observe (applyVM p r (scalar r.2 rs d x)) = refScalar p (snapshot r) rs d x := by
  cases x <;> apply commit_eq

def dispatchRef (p : Env) (a : State) (i : Ins) : Except Err (State × Event) :=
  let s := a.1
  let next := a.2.pc + 1
  let put := commitRef p a
  match i with
  | .nop => put [] [] none next .running
  | .halt => put [] [] none next .halted
  | .jmp k => put [] [] none k .running
  | .br c y n => put [obs s c] [] none (if flag (reg s c) then y else n) .running
  | .assertion c => put [obs s c] [] none next (if flag (reg s c) then .running else .assertion)
  | .const d v => put [] [(.reg d,v)] none next .running
  | .mov d x => put [obs s x] [(.reg d,reg s x)] none next .running
  | .binary op d x y => refScalar p a [obs s x,obs s y] d (p.binary op (reg s x) (reg s y))
  | .unary op d x => refScalar p a [obs s x] d (p.unary op (reg s x))
  | .select d c y n =>
    let v := if flag (reg s c) then reg s y else reg s n
    put [obs s c,obs s y,obs s n] [(.reg d,v)] none next .running
  | .emit c x => put [obs s x] [] (some (c,reg s x)) next .running
  | .store x y =>
    let k := word (reg s x)
    let rs := [obs s x,obs s y]
    if k < p.capacity then put rs [(.heap k,reg s y)] none next .running
    else put rs [] none next .address
  | .load d x =>
    let k := word (reg s x)
    if k < p.capacity then
      let val := (s.mem (.heap k)).getD p.defaultVal
      put [obs s x,(.heap k,val)] [(.reg d,val)] none next .running
    else put [obs s x] [] none next .address
  | .read d c =>
    let pos := word ((s.mem .cursor).getD (.word 0))
    let rs : List Write := [(.cursor,.word pos)]
    match p.tape pos with
    | none => put rs [] none next .emptyTape
    | some (ch,v) =>
      if ch = c ∧ p.kind v = p.channelType c then
        put rs [(.reg d,v),(.cursor,.word (pos+1))] none next .running
      else put rs [] none next .mismatch

set_option maxHeartbeats 1000000 in
theorem dispatch_equivalence (p : Env) (r : Root) (i : Ins) :
    project observe (applyVM p r (evaluate p (view r.1) r.2 i)) =
    dispatchRef p (snapshot r) i := by
  cases i <;> simp only [evaluate, dispatchRef, snapshot] <;>
    (repeat' first | apply commit_eq | apply scalar_eq | split)

def vmStep (p : Env) (r : Root) : Except Err (Root × Event) :=
  if r.2.status ≠ .running then .error .terminal else
  if r.2.fuel = 0 then .error .invariant else
  applyVM p r (evaluate p (view r.1) r.2 (p.code r.2.pc))

def refStep (p : Env) (s : State) : Except Err (State × Event) :=
  if s.2.status ≠ .running then .error .terminal else
  if s.2.fuel = 0 then .error .invariant else
  dispatchRef p s (p.code s.2.pc)

theorem step_equivalence (p : Env) (r : Root) :
    project observe (vmStep p r) = refStep p (snapshot r) := by
  simp only [vmStep, refStep, snapshot]
  split
  · rfl
  split
  · rfl
  exact dispatch_equivalence p r _

def advance (p : Env) (r : Root) : Except Err (Root × Template) :=
  let t := evaluate p (view r.1) r.2 (p.code r.2.pc)
  match applyVM p r t with
  | .error e => .error e
  | .ok (next,_) => .ok (next,t)

def expand (x : Root × Template) : State × Event :=
  (snapshot x.1,{x.2.event with status := x.1.2.status})


/- Observe each template at the fuel level of its own successor. -/
def recordedStep (p : Env) (r : Root) : Except Err (Root × Event) :=
  if r.2.status ≠ .running then .error .terminal else
  if r.2.fuel = 0 then .error .invariant else
  project (fun x => (x.1,(expand x).2)) (advance p r)

theorem recorded_step_eq (p : Env) (r : Root) :
    recordedStep p r = vmStep p r := by
  unfold recordedStep vmStep
  split
  · rfl
  split
  · rfl
  unfold advance
  generalize evaluate p (view r.1) r.2 (p.code r.2.pc) = t
  by_cases h : r.2.step ≥ 2^64-1
  · simp [applyVM, h, project]
  cases hp : patch p.toLayout r.1 t.event.writes t.event.emitted.toList with
  | error e => simp [applyVM, h, hp, project]
  | ok s =>
    by_cases hb : p.bytes (view s) > 33554432 <;>
      simp [applyVM, h, hp, hb, project, expand]

theorem recorder_callback (p : Env) (r : Root) (hr : r.2.status = .running)
    (hf : r.2.fuel ≠ 0) :
    project expand (advance p r) = refStep p (snapshot r) := by
  rw [← step_equivalence, ← recorded_step_eq]
  simp only [recordedStep, hr, hf, ne_eq, not_true_eq_false, if_false]
  cases advance p r with
  | error => rfl
  | ok x => rfl

def trace {α β : Type} (run : α → Except Err (α × β))
    (stop : α → Bool) : Nat → α → Except Err (α × List β)
  | 0, s => .ok (s,[])
  | n+1, s =>
    if stop s then .ok (s,[]) else
    match run s with
    | .error e => .error e
    | .ok (next,v) =>
      match trace run stop n next with
      | .error e => .error e
      | .ok (last,vs) => .ok (last,v::vs)

def done (s : State) := decide (s.2.status ≠ Status.running)
def observeTrace (x : Root × List Event) : State × List Event := (snapshot x.1,x.2)

theorem trace_equivalence (p : Env) (n : Nat) (r : Root) :
    project observeTrace (trace (vmStep p) (fun x => done (snapshot x)) n r) =
    trace (refStep p) done n (snapshot r) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [trace, trace]
    split
    · rfl
    rw [← step_equivalence]
    cases vmStep p r with
    | error => rfl
    | ok pair =>
      obtain ⟨next,v⟩ := pair
      simp only [project, observe]
      rw [← ih next]
      cases trace (vmStep p) (fun x => done (snapshot x)) n next with
      | error => rfl
      | ok result => obtain ⟨last,vs⟩ := result; rfl

theorem recorded_trace_eq (p : Env) (n : Nat) (r : Root) :
    project observeTrace (trace (recordedStep p) (fun x => done (snapshot x)) n r) =
    trace (refStep p) done n (snapshot r) := by
  rw [show recordedStep p = vmStep p from funext (recorded_step_eq p)]
  exact trace_equivalence p n r

#print axioms recorded_trace_eq

#print axioms patch_refinement
#print axioms recorder_callback
#print axioms trace_equivalence
end Janus.Simulation

namespace Janus.Rational

abbrev Pair := Int × Int

def cancel (n d : Int) : Pair :=
  let g : Int := Int.gcd n d
  (n / g, d / g)

def normalize (x : Pair) : Pair :=
  if x.2 < 0 then cancel (-x.1) (-x.2) else cancel x.1 x.2

def scale (k : Int) (x : Pair) : Pair := (k*x.1,k*x.2)

theorem cancel_scale (k n d : Int) (hk : k > 0) :
    cancel (k*n) (k*d) = cancel n d := by
  have hg : (Int.gcd (k*n) (k*d) : Int) = k * (Int.gcd n d : Int) := by
    unfold Int.gcd
    rw [Int.natAbs_mul, Int.natAbs_mul, Nat.gcd_mul_left, Int.natCast_mul,
        Int.natAbs_of_nonneg (by omega : 0 ≤ k)]
  simp only [cancel, hg, Int.mul_ediv_mul_of_pos _ _ hk]

theorem normalize_scale (k : Int) (x : Pair) (hk : k > 0) :
    normalize (scale k x) = normalize x := by
  by_cases h : x.2 < 0
  · have hn := Int.mul_neg_of_pos_of_neg hk h
    simp only [normalize, scale, h, hn, if_true, ← Int.mul_neg]
    exact cancel_scale k _ _ hk
  · have hn := Int.mul_nonneg (by omega : 0 ≤ k) (by omega : 0 ≤ x.2)
    simp only [normalize, scale, h, show ¬ k*x.2 < 0 by omega, if_false]
    exact cancel_scale k _ _ hk

inductive Op where
  | add | sub | mul | div | rem
  deriving DecidableEq

def direct (op : Op) (a b c d : Int) : Pair :=
  match op with
  | .add => (a*d+c*b,b*d)
  | .sub => (a*d-c*b,b*d)
  | .mul => (a*c,b*d)
  | .div => (a*d,b*c)
  | .rem => (0,0)

def cross (a b c d : Int) : Pair :=
  let g : Int := Int.gcd a d
  let h : Int := Int.gcd c b
  ((a/g)*(c/h),(b/h)*(d/g))

def reduced (op : Op) (a b c d : Int) : Pair :=
  let g : Int := Int.gcd b d
  match op with
  | .add => (a*(d/g)+c*(b/g),(b/g)*d)
  | .sub => (a*(d/g)-c*(b/g),(b/g)*d)
  | .mul => cross a b c d
  | .div => cross a b d c
  | .rem => (0,0)

theorem gcd_pos (a b : Int) (hb : b ≠ 0) : (Int.gcd a b : Int) > 0 := by
  have h := Nat.gcd_pos_of_pos_right a.natAbs (Int.natAbs_pos.mpr hb)
  unfold Int.gcd
  omega

theorem cross_factor (a b c d : Int) (hb : b ≠ 0) (hd : d ≠ 0) :
    ∃ k : Int, k > 0 ∧ (a*c,b*d) = scale k (cross a b c d) := by
  let g : Int := Int.gcd a d
  let h : Int := Int.gcd c b
  have ha : g*(a/g) = a := Int.mul_ediv_cancel_of_dvd Int.gcd_dvd_left
  have hd' : g*(d/g) = d := Int.mul_ediv_cancel_of_dvd Int.gcd_dvd_right
  have hc : h*(c/h) = c := Int.mul_ediv_cancel_of_dvd Int.gcd_dvd_left
  have hb' : h*(b/h) = b := Int.mul_ediv_cancel_of_dvd Int.gcd_dvd_right
  refine ⟨g*h, Int.mul_pos (gcd_pos a d hd) (gcd_pos c b hb), ?_⟩
  change (a*c,b*d) = (g*h*((a/g)*(c/h)),g*h*((b/h)*(d/g)))
  apply Prod.ext
  · change a*c = _
    calc
      _ = (g*(a/g))*(h*(c/h)) := by rw [ha,hc]
      _ = g*h*((a/g)*(c/h)) := by ac_rfl
  · change b*d = _
    calc
      _ = (h*(b/h))*(g*(d/g)) := by rw [hb',hd']
      _ = g*h*((b/h)*(d/g)) := by ac_rfl

theorem factor (op : Op) (a b c d : Int) (hb : b ≠ 0) (hd : d ≠ 0)
    (hc : op = .div → c ≠ 0) :
    ∃ k : Int, k > 0 ∧ direct op a b c d = scale k (reduced op a b c d) := by
  let g : Int := Int.gcd b d
  have h₁ : g*(a*(d/g)) = a*d := by
    rw [Int.mul_left_comm, Int.mul_ediv_cancel_of_dvd (Int.gcd_dvd_right (a:=b) (b:=d))]
  have h₂ : g*(c*(b/g)) = c*b := by
    rw [Int.mul_left_comm, Int.mul_ediv_cancel_of_dvd (Int.gcd_dvd_left (a:=b) (b:=d))]
  have h₃ : g*((b/g)*d) = b*d := by
    rw [← Int.mul_assoc, Int.mul_ediv_cancel_of_dvd (Int.gcd_dvd_left (a:=b) (b:=d))]
  cases op with
  | mul => exact cross_factor a b c d hb hd
  | div => exact cross_factor a b d c hb (hc rfl)
  | rem => exact ⟨1,by decide,by simp [direct, scale, reduced]⟩
  | add =>
    refine ⟨g,gcd_pos b d hd,?_⟩
    change (a*d+c*b,b*d) = (g*(a*(d/g)+c*(b/g)),g*((b/g)*d))
    rw [Int.mul_add,h₁,h₂,h₃]
  | sub =>
    refine ⟨g,gcd_pos b d hd,?_⟩
    change (a*d-c*b,b*d) = (g*(a*(d/g)-c*(b/g)),g*((b/g)*d))
    rw [Int.mul_sub,h₁,h₂,h₃]

theorem rational_equivalence (op : Op) (a b c d : Int) (hb : b ≠ 0) (hd : d ≠ 0)
    (hc : op = .div → c ≠ 0) :
    normalize (direct op a b c d) = normalize (reduced op a b c d) := by
  obtain ⟨k,hk,h⟩ := factor op a b c d hb hd hc
  rw [h,normalize_scale k _ hk]

#print axioms rational_equivalence
end Janus.Rational

namespace Janus.Rational

def bits (x : Int) := if x.natAbs = 0 then 0 else x.natAbs.log2 + 1

theorem bits_le (x : Int) (n : Nat) : bits x ≤ n ↔ x.natAbs < 2^n := by
  unfold bits
  split
  next h => rw [h]; exact iff_of_true (Nat.zero_le _) (Nat.pow_pos (by decide))
  next h => exact Nat.log2_lt h

theorem direct_bound (op : Op) (a b c d : Int) (w : Nat)
    (ha : bits a ≤ w) (hb : bits b ≤ w) (hc : bits c ≤ w) (hd : bits d ≤ w) :
    bits (direct op a b c d).1 ≤ 2*w+1 ∧ bits (direct op a b c d).2 ≤ 2*w+1 := by
  have prod (x y : Int) (hx : bits x ≤ w) (hy : bits y ≤ w) :
      (x*y).natAbs < 2^w * 2^w := by
    rw [Int.natAbs_mul]
    have h₁ := (bits_le x w).mp hx
    have h₂ := (bits_le y w).mp hy
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt h₁))
      (Nat.mul_lt_mul_of_pos_left h₂ (Nat.pow_pos (by decide)))
  have ac := prod a c ha hc
  have bd := prod b d hb hd
  have ad := prod a d ha hd
  have cb := prod c b hc hb
  have bc := prod b c hb hc
  have plus := Int.natAbs_add_le (a*d) (c*b)
  have minus := Int.natAbs_sub_le (a*d) (c*b)
  have power : 2^(2*w+1) = 2^w * 2^w * 2 := by
    rw [show 2*w = w+w by omega, Nat.pow_succ, Nat.pow_add]
  rw [bits_le, bits_le, power]
  cases op <;> simp only [direct, Int.natAbs_zero] <;> omega

theorem scale_bound (k x : Int) (hk : k > 0) : bits x ≤ bits (k*x) := by
  apply (bits_le _ _).mpr
  have h := (bits_le (k*x) _).mp (Nat.le_refl _)
  rw [Int.natAbs_mul] at h
  exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr (by omega))) h

def allowed (x : Pair) (limit work : Nat) : Prop :=
  bits x.1 ≤ 2*limit+1 ∧ bits x.2 ≤ 2*limit+1 ∧
  max (bits x.1) 1 * max (bits x.2) 1 * 4 ≤ work

theorem budget (x : Pair) (w limit work : Nat) (hw : 1 ≤ w) (hl : w ≤ limit)
    (pre : w*w*64 ≤ work) (ha : bits x.1 ≤ 2*w+1) (hb : bits x.2 ≤ 2*w+1) :
    allowed x limit work := by
  refine ⟨by omega,by omega,?_⟩
  have h₁ : max (bits x.1) 1 ≤ 4*w := by omega
  have h₂ : max (bits x.2) 1 ≤ 4*w := by omega
  apply Nat.le_trans (Nat.mul_le_mul_right 4 (Nat.mul_le_mul h₁ h₂))
  rw [show 4*w*(4*w)*4 = w*w*64 from by
    change 4*w*(4*w)*4 = w*w*(4*4*4)
    ac_rfl]
  exact pre

inductive Failure where
  | invalidOp | divideByZero | limit

def checked (path : Op → Int → Int → Int → Int → Pair) (op : Op)
    (a b c d : Int) (limit work : Nat) : Except Failure Pair :=
  if op = .rem then .error .invalidOp else
  if op = .div ∧ c = 0 then .error .divideByZero else
  let w := max (max (max (max (bits a) (bits b)) (bits c)) (bits d)) 1
  if w*w*64 > work then .error .limit else
  let x := path op a b c d
  if bits x.1 > 2*limit+1 ∨ bits x.2 > 2*limit+1 ∨
      max (bits x.1) 1 * max (bits x.2) 1 * 4 > work then .error .limit else
  if x.2 = 0 then .error .divideByZero else
  let y := normalize x
  if bits y.1 > limit ∨ bits y.2 > limit then .error .limit else .ok y

theorem checked_equivalence (op : Op) (a b c d : Int) (limit work : Nat)
    (hb : b ≠ 0) (hd : d ≠ 0) (hl : 1 ≤ limit)
    (ha' : bits a ≤ limit) (hb' : bits b ≤ limit)
    (hc' : bits c ≤ limit) (hd' : bits d ≤ limit) :
    checked direct op a b c d limit work = checked reduced op a b c d limit work := by
  simp only [checked]
  split
  · rfl
  split
  · rfl
  next h =>
    have hc : op = .div → c ≠ 0 := fun e z => h ⟨e,z⟩
    let w := max (max (max (max (bits a) (bits b)) (bits c)) (bits d)) 1
    by_cases hw : w*w*64 > work
    · unfold w at hw
      rw [if_pos hw, if_pos hw]
    have pre : w*w*64 ≤ work := by omega
    have hw' : 1 ≤ w := by unfold w; omega
    have lim : w ≤ limit := by unfold w; omega
    obtain ⟨h₁,h₂⟩ := direct_bound op a b c d w (by unfold w; omega)
      (by unfold w; omega) (by unfold w; omega) (by unfold w; omega)
    have hD := budget (direct op a b c d) w limit work hw' lim pre h₁ h₂
    obtain ⟨k,hk,hk'⟩ := factor op a b c d hb hd hc
    rw [hk'] at h₁ h₂
    have hR := budget (reduced op a b c d) w limit work hw' lim pre
      (Nat.le_trans (scale_bound k _ hk) h₁) (Nat.le_trans (scale_bound k _ hk) h₂)
    have guard (x : Pair) (hx : allowed x limit work) :
        ¬ (bits x.1 > 2*limit+1 ∨ bits x.2 > 2*limit+1 ∨
        max (bits x.1) 1 * max (bits x.2) 1 * 4 > work) := by
      unfold allowed at hx
      omega
    have hz : (direct op a b c d).2 = 0 ↔ (reduced op a b c d).2 = 0 := by
      rw [hk']
      change k * (reduced op a b c d).2 = 0 ↔ _
      simp [Int.mul_eq_zero, show k ≠ 0 by omega]
    unfold w at hw
    rw [if_neg hw, if_neg hw, if_neg (guard _ hD), if_neg (guard _ hR)]
    simp only [hz, rational_equivalence op a b c d hb hd hc]

#print axioms checked_equivalence
end Janus.Rational

namespace Janus.Simulation

def chronological (base : Memory) (xs : List (Loc × Option Val)) : Memory :=
  xs.foldl (fun m e q => if q = e.1 then e.2 else m q) base

theorem overlay_reverse (base : Memory) (xs : List (Loc × Option Val)) :
    chronological base xs.reverse = lookup base xs := by
  induction xs with
  | nil => rfl
  | cons p tail ih =>
    obtain ⟨k,v⟩ := p
    unfold chronological at *
    rw [List.reverse_cons, List.foldl_append, ih]
    rfl

#print axioms overlay_reverse
end Janus.Simulation

namespace Janus.Simulation

/- A register key and a heap key can have identical indices. Project a mixed
   write history to the relevant root before interpreting tombstones. -/
abbrev Entry := Loc × Option Val
abbrev CellEdit := Nat × Option Val

def regEdit : Entry → Option CellEdit
  | (.reg i,v) => some (i,v)
  | _ => none

def heapEdit : Entry → Option CellEdit
  | (.heap i,v) => some (i,v)
  | _ => none

def cursorAt (base : Option Val) : List Entry → Option Val
  | [] => base
  | (.cursor,v) :: _ => v
  | _ :: xs => cursorAt base xs

def rootAt (base : Nat → Option Val) (log : List CellEdit) : Nat → Option Val :=
  log.foldl (fun m e q => if e.1 = q then e.2 else m q) base

theorem root_snoc (base : Nat → Option Val) (xs : List CellEdit)
    (key q : Nat) (v : Option Val) :
    rootAt base (xs ++ [(key,v)]) q = if key = q then v else rootAt base xs q := by
  unfold rootAt
  rw [List.foldl_append]
  rfl

def splitView (base : Memory) (xs : List Entry) : Memory
  | .reg i => rootAt (fun k => base (.reg k)) (xs.filterMap regEdit).reverse i
  | .heap i => rootAt (fun k => base (.heap k)) (xs.filterMap heapEdit).reverse i
  | .cursor => cursorAt (base .cursor) xs

theorem split_lookup (base : Memory) (xs : List Entry) (q : Loc) :
    splitView base xs q = lookup base xs q := by
  induction xs with
  | nil => cases q <;> rfl
  | cons p tail ih =>
    obtain ⟨k,v⟩ := p
    cases q <;> cases k <;>
      simp [splitView, regEdit, heapEdit, List.filterMap_cons, root_snoc,
            cursorAt, lookup, eq_comm] at ih ⊢ <;> simp_all

def fromRoots (s : Store) : Flat := ⟨splitView s.base s.log,s.revOutput.reverse⟩

theorem materialized (s : Store) : fromRoots s = view s := by
  have h : splitView s.base s.log = lookup s.base s.log := funext (split_lookup s.base s.log)
  unfold fromRoots view
  rw [h]

theorem patch_roots (l : Layout) (s : Store) (ws : List Write) (os : List Item) :
    project fromRoots (patch l s ws os) = direct l (fromRoots s) ws os := by
  rw [show fromRoots = view from funext materialized]
  exact patch_refinement l s ws os

/- The decoder supplies validated rational operands. Non-rational operations
   retain the surrounding environment's binary operation. -/
structure Input where
  op : Rational.Op
  a : Int
  b : Int
  c : Int
  d : Int
  limit : Nat
  work : Nat
  hb : b ≠ 0
  hd : d ≠ 0
  hl : 1 ≤ limit
  ha' : Rational.bits a ≤ limit
  hb' : Rational.bits b ≤ limit
  hc' : Rational.bits c ≤ limit
  hd' : Rational.bits d ≤ limit

abbrev Decode := Bin → Val → Val → Option Input
abbrev Encode := Except Rational.Failure Rational.Pair → Except Nat Val
abbrev Path := Rational.Op → Int → Int → Int → Int → Rational.Pair

def usingPath (p : Env) (decode : Decode) (encode : Encode) (path : Path) : Env :=
  {p with binary := fun op x y =>
    match decode op x y with
    | none => p.binary op x y
    | some z => encode (Rational.checked path z.op z.a z.b z.c z.d z.limit z.work)}

theorem path_eq (p : Env) (decode : Decode) (encode : Encode) :
    usingPath p decode encode Rational.reduced = usingPath p decode encode Rational.direct := by
  unfold usingPath
  congr 1
  funext op x y
  cases decode op x y with
  | none => rfl
  | some z =>
    exact congrArg encode (Rational.checked_equivalence z.op z.a z.b z.c z.d z.limit z.work
        z.hb z.hd z.hl z.ha' z.hb' z.hc' z.hd').symm

theorem split_trace (p : Env) (decode : Decode) (encode : Encode) (n : Nat) (r : Root) :
    project observeTrace (trace (recordedStep (usingPath p decode encode Rational.reduced))
      (fun x => done (snapshot x)) n r) =
    trace (refStep (usingPath p decode encode Rational.direct)) done n (fromRoots r.1,r.2) := by
  rw [path_eq, materialized]
  exact recorded_trace_eq _ n r

#print axioms patch_roots
#print axioms split_trace
end Janus.Simulation
