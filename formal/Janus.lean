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
  unfold dispatch
  rw [← hp, hw]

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
