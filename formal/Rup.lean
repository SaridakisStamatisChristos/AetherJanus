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

end JanusRup
