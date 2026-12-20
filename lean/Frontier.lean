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
  | recordedObservation | duplicateObservation | conflictingObservation
  | pendingVerification | refused | unrelated
  deriving DecidableEq, Repr

structure Observation where
  record : String
  sign : Int
  deriving DecidableEq, Repr

structure Slot where
  id : String
  kind : Kind
  support : Int
  deps : List String
  observations : List Observation := []
  deriving DecidableEq, Repr

structure Evidence where
  target : String
  type : EvType
  /-- Output of input validation, true for nonblank text. -/
  documented : Bool := false
  sign : Int := 0
  record : String := ""

def isOpen : Kind → Bool
  | .conjecture | .result | .conditional => true
  | _ => false

def recordedSign (s : Slot) (record : String) : Option Int :=
  (s.observations.find? (fun entry => entry.record == record)).map Observation.sign

def assess (s : Slot) (ev : Evidence) : Disposition :=
  let mine := ev.target != "" && ev.target == s.id
  let premise := ev.target != "" && ev.type == .premise && s.kind == .conditional &&
    s.deps.contains ev.target
  if mine && isOpen s.kind && ev.type == .observation && ev.documented &&
      (ev.sign == -1 || ev.sign == 1) then
    match recordedSign s ev.record with
    | none => .recordedObservation
    | some sign => if sign == ev.sign then .duplicateObservation else .conflictingObservation
  else if (mine || premise) && ev.documented && ev.type != .observation then .pendingVerification
  else if mine || premise then .refused
  else .unrelated

def update (s : Slot) (ev : Evidence) : Slot :=
  if assess s ev == .recordedObservation then
    { s with support := s.support + ev.sign, observations := ⟨ev.record, ev.sign⟩ :: s.observations }
  else s

def apply (s : Slot) : List Evidence → Slot
  | [] => s
  | ev :: evs => apply (update s ev) evs

def ledgerTotal (s : Slot) : Int := (s.observations.map Observation.sign).sum

theorem update_preserves_tally (s : Slot) (ev : Evidence) (h : s.support = ledgerTotal s) :
    (update s ev).support = ledgerTotal (update s ev) := by
  by_cases admitted : assess s ev = .recordedObservation
  · simp [update, admitted, ledgerTotal, h, Int.add_comm]
  · simpa [update, admitted] using h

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

theorem recorded_key_blocks_another_observation (s : Slot) (ev : Evidence) (sign : Int)
    (h : recordedSign s ev.record = some sign) : assess s ev ≠ .recordedObservation := by
  simp only [assess, h]
  repeat' split <;> simp_all

theorem recorded_key_preserves_slot (s : Slot) (ev : Evidence) (sign : Int)
    (h : recordedSign s ev.record = some sign) : update s ev = s := by
  simp [update, recorded_key_blocks_another_observation s ev sign h]

theorem replay_idempotent (s : Slot) (ev : Evidence) : update (update s ev) ev = update s ev := by
  by_cases h : assess s ev = .recordedObservation
  · apply recorded_key_preserves_slot _ _ ev.sign
    simp [update, h, recordedSign]
  · simp [update, h]

theorem update_retains_recorded_sign (s : Slot) (ev : Evidence) (record : String) (sign : Int)
    (h : recordedSign s record = some sign) : recordedSign (update s ev) record = some sign := by
  by_cases same : ev.record = record
  · rw [← same] at h ⊢
    rw [recorded_key_preserves_slot s ev sign h]
    exact h
  · by_cases admitted : assess s ev = .recordedObservation
    · simpa [update, admitted, recordedSign, same] using h
    · simpa [update, admitted] using h

theorem stream_retains_recorded_sign (s : Slot) (evs : List Evidence) (record : String) (sign : Int)
    (h : recordedSign s record = some sign) : recordedSign (apply s evs) record = some sign := by
  induction evs generalizing s with
  | nil => exact h
  | cons ev evs ih => exact ih _ (update_retains_recorded_sign s ev record sign h)

theorem replay_after_other_submissions (s : Slot) (ev : Evidence) (evs : List Evidence)
    (h : assess s ev = .recordedObservation) :
    update (apply (update s ev) evs) ev = apply (update s ev) evs := by
  apply recorded_key_preserves_slot _ _ ev.sign
  apply stream_retains_recorded_sign
  simp [update, h, recordedSign]

end Frontier
