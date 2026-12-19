/-!
# The typed frontier

Slots carry a kind; evidence is typed by what it can do. These theorems are the frontier's
guarantees, whatever evidence arrives and in whatever order.
-/

namespace Frontier

inductive Kind
  | established | result | conditional | conjecture | analogy | obstruction | indeterminate | norm
  deriving DecidableEq

inductive Domain
  | mathematical | empirical
  deriving DecidableEq

inductive EvType
  | proof | replication | observation | counterexample | premise | review
  deriving DecidableEq

structure Slot where
  id : String
  kind : Kind
  domain : Domain
  support : Int
  deps : List String
  owners : List String

structure Evidence where
  target : String
  type : EvType
  independent : Bool := false
  sign : Int := 0
  by_ : String := ""
  newKind : Kind := .norm

def isOpen : Kind → Bool
  | .conjecture | .result | .conditional => true
  | _ => false

/-- What one piece of evidence does to one slot. -/
def update (s : Slot) (ev : Evidence) : Slot :=
  let mine := ev.target == s.id
  if mine && ev.type == .proof && s.kind == .conjecture && s.domain == .mathematical then
    { s with kind := .established }
  else if mine && ev.type == .replication && s.kind == .conjecture && ev.independent then
    { s with kind := .result }
  else if mine && ev.type == .counterexample && isOpen s.kind then
    { s with kind := .obstruction }
  else if ev.type == .premise && s.kind == .conditional && s.deps.contains ev.target then
    { s with kind := .indeterminate }
  else if mine && ev.type == .observation && isOpen s.kind then
    { s with support := s.support + ev.sign }
  else if mine && ev.type == .review && s.kind == .norm && s.owners.contains ev.by_ &&
      !(ev.newKind == .established) then
    { s with kind := ev.newKind }
  else s

/-- A stream of evidence, applied in order. -/
def apply (s : Slot) : List Evidence → Slot
  | [] => s
  | ev :: evs => apply (update s ev) evs

/-- An analogy is never promoted, by one piece of evidence. -/
theorem analogy_fixed (s : Slot) (ev : Evidence) (h : s.kind = .analogy) :
    (update s ev).kind = .analogy := by
  unfold update
  rw [h]
  simp only [show (Kind.analogy == .conjecture) = false from rfl, show (Kind.analogy == .conditional) = false from rfl, show (Kind.analogy == .norm) = false from rfl, isOpen, Bool.and_false, Bool.false_and]
  exact h

/-- ... nor by any stream of evidence, in any order. -/
theorem analogy_never_promoted (s : Slot) (evs : List Evidence) (h : s.kind = .analogy) :
    (apply s evs).kind = .analogy := by
  induction evs generalizing s with
  | nil => exact h
  | cons ev evs ih => exact ih _ (analogy_fixed s ev h)

/-- An established claim is not moved by evidence of any type. -/
theorem established_fixed (s : Slot) (ev : Evidence) (h : s.kind = .established) :
    (update s ev).kind = .established := by
  unfold update
  rw [h]
  simp only [show (Kind.established == .conjecture) = false from rfl, show (Kind.established == .conditional) = false from rfl, show (Kind.established == .norm) = false from rfl, isOpen, Bool.and_false, Bool.false_and]
  exact h

/-- An obstruction stays closed. -/
theorem obstruction_fixed (s : Slot) (ev : Evidence) (h : s.kind = .obstruction) :
    (update s ev).kind = .obstruction := by
  unfold update
  rw [h]
  simp only [show (Kind.obstruction == .conjecture) = false from rfl, show (Kind.obstruction == .conditional) = false from rfl, show (Kind.obstruction == .norm) = false from rfl, isOpen, Bool.and_false, Bool.false_and]
  exact h

/-- A counterexample closes any open slot it targets. -/
theorem counterexample_closes (s : Slot) (ev : Evidence)
    (ht : ev.target = s.id) (hty : ev.type = .counterexample) (ho : isOpen s.kind = true) :
    (update s ev).kind = .obstruction := by
  have mine : (ev.target == s.id) = true := by rw [ht]; exact BEq.rfl
  unfold update
  dsimp only
  rw [mine, hty, ho]
  rfl

private theorem andParts {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a
  · exact Bool.noConfusion h
  · exact ⟨rfl, h⟩

private theorem ifFalseTrue {α : Type} (a b : α) :
    (if false = true then a else b) = b :=
  if_neg (fun h => Bool.noConfusion h)

/-- Only a proof directed at a mathematical conjecture can newly establish it. -/
theorem established_only_by_proof (s : Slot) (ev : Evidence)
    (hs : s.kind ≠ .established) (h : (update s ev).kind = .established) :
    ev.target = s.id ∧ ev.type = .proof ∧ s.kind = .conjecture ∧ s.domain = .mathematical := by
  unfold update at h
  dsimp only at h
  split at h
  · next guard =>
      have domain := andParts guard
      have kind := andParts domain.1
      have addressed := andParts kind.1
      exact ⟨eq_of_beq addressed.1, eq_of_beq addressed.2, eq_of_beq kind.2, eq_of_beq domain.2⟩
  · split at h
    · exact Kind.noConfusion h
    · split at h
      · exact Kind.noConfusion h
      · split at h
        · exact Kind.noConfusion h
        · split at h
          · exact False.elim (hs h)
          · split at h
            · next guard =>
                have reviewed := (andParts guard).2
                change ev.newKind = .established at h
                rw [h] at reviewed
                exact Bool.noConfusion reviewed
            · exact False.elim (hs h)

/-- A norm changes kind only through review by one of its owners. -/
theorem norm_changes_only_by_owner (s : Slot) (ev : Evidence)
    (hn : s.kind = .norm) (h : (update s ev).kind ≠ .norm) :
    ev.type = .review ∧ s.owners.contains ev.by_ = true := by
  unfold update at h
  dsimp only at h
  rw [hn] at h
  simp only [show (Kind.norm == .conjecture) = false from rfl,
    show (Kind.norm == .conditional) = false from rfl, isOpen, Bool.and_false,
    Bool.false_and, ifFalseTrue] at h
  split at h
  · next guard =>
      have owner := andParts (andParts guard).1
      exact ⟨eq_of_beq (andParts (andParts owner.1).1).2, owner.2⟩
  · exact False.elim (h hn)

/-- A failed premise sends every conditional resting on it to indeterminate. -/
theorem premise_drags (s : Slot) (ev : Evidence)
    (hty : ev.type = .premise) (hk : s.kind = .conditional) (hd : s.deps.contains ev.target = true) :
    (update s ev).kind = .indeterminate := by
  unfold update
  dsimp only
  rw [hty, hk, hd]
  simp only [show (EvType.premise == .proof) = false from rfl,
    show (EvType.premise == .replication) = false from rfl,
    show (EvType.premise == .counterexample) = false from rfl, Bool.and_false, Bool.false_and]
  rfl

end Frontier
