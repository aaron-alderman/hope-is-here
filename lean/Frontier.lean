/-!
# Frontier intake

Evidence from an untrusted caller may be recorded for review. No classification
change is implemented here. A recorded observation is a unit bookkeeping entry.
-/
namespace Frontier

inductive Kind
  | established | result | conditional | conjecture | analogy | obstruction | indeterminate | norm
  deriving DecidableEq, Repr

inductive EvType
  | proof | replication | observation | counterexample | premise | review | invalidation | candidate
  deriving DecidableEq, Repr

inductive Disposition
  | recordedObservation | pendingVerification | refused | unrelated
  deriving DecidableEq, Repr

structure Slot where
  id : String
  kind : Kind
  support : Int
  deps : List String

structure Evidence where
  target : String
  type : EvType
  /-- Output of input validation, true for nonblank text. -/
  documented : Bool := false
  sign : Int := 0

def isOpen : Kind → Bool
  | .conjecture | .result | .conditional => true
  | _ => false

def assess (s : Slot) (ev : Evidence) : Disposition :=
  let mine := ev.target != "" && ev.target == s.id
  let premise := ev.target != "" && ev.type == .premise && s.kind == .conditional &&
    s.deps.contains ev.target
  if mine && isOpen s.kind && ev.type == .observation && ev.documented &&
      (ev.sign == -1 || ev.sign == 1) then .recordedObservation
  else if (mine || premise) && ev.documented && ev.type != .observation then .pendingVerification
  else if mine || premise then .refused
  else .unrelated

def update (s : Slot) (ev : Evidence) : Slot :=
  if assess s ev == .recordedObservation then { s with support := s.support + ev.sign }
  else s

def apply (s : Slot) : List Evidence → Slot
  | [] => s
  | ev :: evs => apply (update s ev) evs

theorem intake_preserves_kind (s : Slot) (ev : Evidence) : (update s ev).kind = s.kind := by
  unfold update
  split <;> rfl

theorem stream_preserves_kind (s : Slot) (evs : List Evidence) :
    (apply s evs).kind = s.kind := by
  induction evs generalizing s with
  | nil => rfl
  | cons ev evs ih => exact (ih _).trans (intake_preserves_kind s ev)

theorem analogy_never_promoted (s : Slot) (evs : List Evidence) (h : s.kind = .analogy) :
    (apply s evs).kind = .analogy :=
  (stream_preserves_kind s evs).trans h

theorem undecided_intake_preserves_support (s : Slot) (ev : Evidence)
    (h : assess s ev ≠ .recordedObservation) : (update s ev).support = s.support := by
  unfold update
  have h' : (assess s ev == .recordedObservation) = false := by simp [h]
  simp [h']

theorem recorded_observation_is_unit (s : Slot) (ev : Evidence)
    (h : assess s ev = .recordedObservation) : ev.sign = -1 ∨ ev.sign = 1 := by
  by_cases hn₁ : ev.sign = -1
  · exact Or.inl hn₁
  by_cases hn₂ : ev.sign = 1
  · exact Or.inr hn₂
  · unfold assess at h
    simp [hn₁, hn₂] at h
    split at h
    · contradiction
    · split at h <;> contradiction

theorem documented_established_challenge_is_queued (s : Slot) (ev : Evidence)
    (ht : ev.target = s.id) (hid : s.id ≠ "") (hkind : s.kind = .established)
    (he : ev.type = .counterexample) (hr : ev.documented = true) :
    assess s ev = .pendingVerification := by
  simp [assess, ht, hid, hkind, he, hr, isOpen]

end Frontier
