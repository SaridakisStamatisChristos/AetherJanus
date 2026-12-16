import Lean

namespace JanusReadTrace

-- A deterministic query tree models an instruction that may choose later
-- read locations using previously observed values (dynamic address, cursor,
-- branch, resource checks). Its result is a detached, immutable effect.
inductive Query (I V A : Type) where
  | pure : A → Query I V A
  | ask : I → (V → Query I V A) → Query I V A

def run {I V A : Type} (q : Query I V A) (s : I → V) : A × List (I × V) :=
  match q with
  | .pure a => (a, [])
  | .ask i next =>
      let v := s i
      let tail := run (next v) s
      (tail.1, (i,v) :: tail.2)

def agrees {I V : Type} (reads : List (I × V)) (s : I → V) : Prop :=
  ∀ r, r ∈ reads → s r.1 = r.2

theorem ordered_read_substitution {I V A : Type} (q : Query I V A)
    (s t : I → V) (h : agrees (run q s).2 t) :
    run q t = run q s := by
  induction q with
  | pure a => rfl
  | ask i next ih =>
    have hv : t i = s i := h (i,s i) (by simp [run])
    have ht : agrees (run (next (s i)) s).2 t := by
      intro r hr
      apply h r
      simp only [run, List.mem_cons]
      exact Or.inr hr
    simp only [run, hv]
    rw [ih (s i) ht]

inductive Location where
  | reg : Nat → Location
  | heap : Nat → Location
  | cursor
  | tapeChannel : Nat → Location
  | tapeValue : Nat → Location
  | fuel
  | outputLength
  | pc
  deriving DecidableEq

inductive Outcome where
  | write : Location → Nat → Outcome
  | tapeWrite : Location → Nat → Nat → Outcome
  | fault : Nat → Outcome
  | hostLimit
  | emit : Nat → Outcome
  deriving DecidableEq

def load (dst index capacity : Nat) : Query Location Nat Outcome :=
  .ask (.reg index) fun address =>
    if address < capacity then
      .ask (.heap address) fun value => .pure (.write (.reg dst) value)
    else .pure (.fault 7)

def tapeRead (dst channel length : Nat) : Query Location Nat Outcome :=
  .ask .cursor fun cursor =>
    if cursor < length then
      .ask (.tapeChannel cursor) fun actual =>
        if actual = channel then
          .ask (.tapeValue cursor) fun value =>
            .pure (.tapeWrite (.reg dst) value (cursor + 1))
        else .pure (.fault 9)
    else .pure (.fault 8)

def emit (src limit : Nat) : Query Location Nat Outcome :=
  .ask (.reg src) fun v =>
    .ask .outputLength fun n =>
      if n < limit then .pure (.emit v) else .pure .hostLimit

theorem load_substitution (dst index capacity : Nat) (s t : Location → Nat)
    (h : agrees (run (load dst index capacity) s).2 t) :
    run (load dst index capacity) t = run (load dst index capacity) s :=
  ordered_read_substitution _ s t h

theorem tape_substitution (dst channel length : Nat) (s t : Location → Nat)
    (h : agrees (run (tapeRead dst channel length) s).2 t) :
    run (tapeRead dst channel length) t = run (tapeRead dst channel length) s :=
  ordered_read_substitution _ s t h

theorem emit_substitution (src limit : Nat) (s t : Location → Nat)
    (h : agrees (run (emit src limit) s).2 t) :
    run (emit src limit) t = run (emit src limit) s :=
  ordered_read_substitution _ s t h

#print axioms ordered_read_substitution
#print axioms load_substitution
#print axioms tape_substitution
#print axioms emit_substitution

end JanusReadTrace
