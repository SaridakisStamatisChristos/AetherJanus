import Lean

namespace JanusRup

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev Formula := List Clause
abbrev Assignment := Nat → Bool

def neg (l : Lit) : Lit := (l.1, !l.2)
def holds (a : Assignment) (l : Lit) : Prop := a l.1 = l.2
def clauseSat (a : Assignment) (c : Clause) : Prop :=
  ∃ l, l ∈ c ∧ holds a l
def models (a : Assignment) (f : Formula) : Prop :=
  ∀ c, c ∈ f → clauseSat a c
def knows (a : Assignment) (xs : Clause) : Prop :=
  ∀ l, l ∈ xs → holds a l

theorem neg_holds (a : Assignment) (l : Lit) :
    holds a (neg l) ↔ ¬ holds a l := by
  rcases l with ⟨i,b⟩
  cases b <;> cases h : a i <;> simp [holds, neg, h]

-- Logical unit-propagation derivations. The Rust checker computes a
-- deterministic scan; this inductive relation specifies each permitted step.
inductive Units (f : Formula) (assumptions : Clause) : Clause → Prop where
  | start : Units f assumptions assumptions
  | unit {known : Clause} {c : Clause} {l : Lit} :
      Units f assumptions known →
      c ∈ f → l ∈ c →
      (∀ x, x ∈ c → x ≠ l → neg x ∈ known) →
      Units f assumptions (l :: known)

theorem units_sound (a : Assignment) (f : Formula) (assumptions known : Clause)
    (hm : models a f) (ha : knows a assumptions)
    (derivation : Units f assumptions known) : knows a known := by
  induction derivation with
  | start => exact ha
  | @unit known c l deriv hc hl rest ih =>
    have hnew : holds a l := by
      obtain ⟨x,hx,htrue⟩ := hm c hc
      by_cases h : x = l
      · simpa [h] using htrue
      · exact False.elim ((neg_holds a x).mp (ih (neg x) (rest x hx h)) htrue)
    intro x hx
    rcases List.mem_cons.mp hx with heq | hm
    · simpa [heq] using hnew
    · exact ih x hm

def conflict (f : Formula) (known : Clause) : Prop :=
  (∃ c, c ∈ f ∧ ∀ l, l ∈ c → neg l ∈ known) ∨
  (∃ l, l ∈ known ∧ neg l ∈ known)

theorem conflict_sound (a : Assignment) (f : Formula) (known : Clause)
    (hm : models a f) (hk : knows a known) (h : conflict f known) : False := by
  rcases h with ⟨c,hc,hn⟩ | ⟨l,hl,hn⟩
  · obtain ⟨l,hl,ht⟩ := hm c hc
    exact (neg_holds a l).mp (hk (neg l) (hn l hl)) ht
  · exact (neg_holds a l).mp (hk (neg l) hn) (hk l hl)

def Rup (f : Formula) (c : Clause) : Prop :=
  ∃ known, Units f (c.map neg) known ∧ conflict f known

theorem rup_implication (a : Assignment) (f : Formula) (c : Clause)
    (hm : models a f) (h : Rup f c) : clauseSat a c := by
  by_cases hs : clauseSat a c
  · exact hs
  · exfalso
    have ha : knows a (c.map neg) := by
      intro l hl
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
      apply (neg_holds a x).mpr
      intro ht
      exact hs ⟨x,hx,ht⟩
    obtain ⟨known,hu,hc⟩ := h
    exact conflict_sound a f known hm (units_sound a f (c.map neg) known hm ha hu) hc

def Checked (f : Formula) : List Clause → Prop
  | [] => False
  | c :: cs => Rup f c ∧ (c = [] ∨ Checked (c :: f) cs)

theorem checked_unsat (a : Assignment) (f : Formula) (steps : List Clause)
    (h : Checked f steps) : ¬ models a f := by
  induction steps generalizing f with
  | nil => exact False.elim h
  | cons c cs ih =>
    intro hm
    have hs : clauseSat a c := rup_implication a f c hm h.1
    rcases h.2 with he | tail
    · subst c
      simp [clauseSat] at hs
    · apply ih (c :: f) tail
      intro d hd
      rcases List.mem_cons.mp hd with he | hd
      · simpa [he] using hs
      · exact hm d hd

#print axioms rup_implication
#print axioms checked_unsat

-- Executable certificate checker using explicit unit and conflict hints.
-- Hints are untrusted; every named clause and every unit condition is checked.
structure UnitHint where
  clause : Clause
  literal : Lit
  deriving Lean.FromJson, Lean.ToJson

inductive ConflictHint where
  | clause : Clause → ConflictHint
  | opposite : Lit → ConflictHint
  deriving Lean.FromJson, Lean.ToJson

structure RupHint where
  units : List UnitHint
  last : ConflictHint
  deriving Lean.FromJson, Lean.ToJson

def unitOK (f : Formula) (known : Clause) (h : UnitHint) : Bool :=
  decide (h.clause ∈ f) && decide (h.literal ∈ h.clause) &&
    h.clause.all (fun x => decide (x = h.literal ∨ neg x ∈ known))

theorem unitOK_sound (f : Formula) (assumptions known : Clause) (h : UnitHint)
    (hu : Units f assumptions known) (ok : unitOK f known h = true) :
    Units f assumptions (h.literal :: known) := by
  simp only [unitOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨hc,hl⟩,rest⟩ := ok
  apply Units.unit hu hc hl
  intro x hx hn
  exact (rest x hx).resolve_left hn

def checkUnits (f : Formula) (known : Clause) : List UnitHint → Option Clause
  | [] => some known
  | h :: hs => if unitOK f known h then checkUnits f (h.literal :: known) hs else none

theorem checkUnits_sound (f : Formula) (assumptions known result : Clause)
    (hints : List UnitHint) (hu : Units f assumptions known)
    (ok : checkUnits f known hints = some result) : Units f assumptions result := by
  induction hints generalizing known with
  | nil =>
    simp [checkUnits] at ok
    simpa [ok] using hu
  | cons h hs ih =>
    simp only [checkUnits] at ok
    split at ok
    · rename_i htest
      exact ih (h.literal :: known) (unitOK_sound f assumptions known h hu htest) ok
    · contradiction

def conflictOK (f : Formula) (known : Clause) : ConflictHint → Bool
  | .clause c => decide (c ∈ f) && c.all (fun x => decide (neg x ∈ known))
  | .opposite l => decide (l ∈ known ∧ neg l ∈ known)

theorem conflictOK_sound (f : Formula) (known : Clause) (h : ConflictHint)
    (ok : conflictOK f known h = true) : conflict f known := by
  cases h with
  | clause c =>
    simp only [conflictOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
    exact Or.inl ⟨c,ok.1,ok.2⟩
  | opposite l =>
    simp only [conflictOK, decide_eq_true_eq] at ok
    exact Or.inr ⟨l,ok.1,ok.2⟩

def checkRup (f : Formula) (c : Clause) (h : RupHint) : Bool :=
  match checkUnits f (c.map neg) h.units with
  | none => false
  | some known => conflictOK f known h.last

theorem checkRup_sound (f : Formula) (c : Clause) (h : RupHint)
    (ok : checkRup f c h = true) : Rup f c := by
  unfold checkRup at ok
  split at ok
  · contradiction
  · rename_i known he
    exact ⟨known, checkUnits_sound f (c.map neg) (c.map neg) known h.units
      Units.start he, conflictOK_sound f known h.last ok⟩

structure ProofRow where
  clause : Clause
  hints : RupHint
  deriving Lean.FromJson, Lean.ToJson

def checkProof (f : Formula) : List ProofRow → Bool
  | [] => false
  | r :: rs => checkRup f r.clause r.hints &&
      (if r.clause = [] then rs.isEmpty else checkProof (r.clause :: f) rs)

theorem checkProof_sound (f : Formula) (rows : List ProofRow)
    (ok : checkProof f rows = true) : Checked f (rows.map ProofRow.clause) := by
  induction rows generalizing f with
  | nil => simp [checkProof] at ok
  | cons r rs ih =>
    simp only [checkProof, Bool.and_eq_true] at ok
    refine ⟨checkRup_sound f r.clause r.hints ok.1, ?_⟩
    by_cases h : r.clause = []
    · exact Or.inl h
    · exact Or.inr (ih (r.clause :: f) (by simpa [h] using ok.2))

theorem executable_checker_unsat (a : Assignment) (f : Formula) (rows : List ProofRow)
    (ok : checkProof f rows = true) : ¬ models a f :=
  checked_unsat a f (rows.map ProofRow.clause) (checkProof_sound f rows ok)

structure Wire where
  formula : Formula
  proof : List ProofRow
  deriving Lean.FromJson, Lean.ToJson

-- Simple signed-literal interchange with the Rust certificate checker.
structure RawUnit where
  clause : List Int
  literal : Int
  deriving Lean.FromJson, Lean.ToJson

structure RawRow where
  clause : List Int
  units : List RawUnit
  conflictClause : List Int
  deriving Lean.FromJson, Lean.ToJson

structure RawWire where
  formula : List (List Int)
  proof : List RawRow
  deriving Lean.FromJson, Lean.ToJson

def decodeLit (x : Int) : Lit := (x.natAbs, x > 0)

def decodeClause (c : List Int) : Clause := c.map decodeLit

def RawWire.decode (w : RawWire) : Wire :=
  ⟨w.formula.map decodeClause, w.proof.map fun r =>
    ⟨decodeClause r.clause,
      ⟨r.units.map (fun h => ⟨decodeClause h.clause, decodeLit h.literal⟩),
        .clause (decodeClause r.conflictClause)⟩⟩⟩

-- Tiny executable sanity fixture, checked in the kernel.
def sampleFormula : Formula := [[(0,true)],[(0,false)]]
def sampleProof : List ProofRow :=
  [⟨[], ⟨[⟨[(0,true)], (0,true)⟩], .clause [(0,false)]⟩⟩]

example : checkProof sampleFormula sampleProof = true := by decide
example : checkProof [[(0,true)]] sampleProof = false := by decide

#print axioms executable_checker_unsat

end JanusRup

-- The executable uses the same function covered by executable_checker_unsat.
def main (args : List String) : IO UInt32 := do
  match args with
  | ["--sample"] =>
    IO.println (Lean.toJson (⟨JanusRup.sampleFormula, JanusRup.sampleProof⟩ : JanusRup.Wire)).compress
    return 0
  | [path] =>
    let input ← IO.FS.readFile path
    match Lean.Json.parse input >>= Lean.fromJson? (α := JanusRup.RawWire) with
    | .error msg => IO.eprintln msg; return 2
    | .ok raw =>
      let wire := raw.decode
      if JanusRup.checkProof wire.formula wire.proof then
        IO.println "LEAN_RUP_VERIFIED"; return 0
      else
        IO.eprintln "LEAN_RUP_REJECTED"; return 1
  | _ => IO.eprintln "usage: lean --run formal/Rup.lean proof.json"; return 2
