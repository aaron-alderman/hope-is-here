import Frontier

open Frontier

def dispositionName : Disposition → String
  | .recordedObservation => "recorded-observation"
  | .duplicateObservation => "duplicate-observation"
  | .conflictingObservation => "conflicting-observation"
  | .pendingVerification => "pending-verification"
  | .refused => "refused"
  | .unrelated => "unrelated"

def main : IO Unit := do
  for (kindName, kind) in [
    ("established", Kind.established), ("result", .result), ("conditional", .conditional),
    ("conjecture", .conjecture), ("analogy", .analogy), ("obstruction", .obstruction),
    ("indeterminate", .indeterminate), ("norm", .norm)] do
    for (typeName, type) in [
      ("proof", EvType.proof), ("replication", .replication), ("observation", .observation),
      ("counterexample", .counterexample), ("premise", .premise), ("review", .review),
      ("invalidation", .invalidation), ("candidate", .candidate)] do
      for target in ["claim", "premise", "unrelated"] do
        for documented in [true, false] do
          for sign in ([-1, 0, 1, 1000] : List Int) do
            let slot : Slot := ⟨"claim", kind, 0, ["premise"], []⟩
            let evidence : Evidence := ⟨target, type, documented, sign, "artifact reference"⟩
            IO.println s!"intake,{kindName},{typeName},{target},{documented},{sign},{dispositionName (assess slot evidence)},{(update slot evidence).support}"

  for (kindName, kind) in [("conjecture", Kind.conjecture), ("conditional", .conditional), ("established", .established)] do
    for firstSign in ([-1, 1] : List Int) do
      for secondSign in ([-1, 1] : List Int) do
        let caseName := s!"{kindName}/{firstSign}/{secondSign}"
        let mut slot : Slot := ⟨"claim", kind, 0, [], []⟩
        let first : Evidence := ⟨"claim", .observation, true, firstSign, "A"⟩
        let second : Evidence := ⟨"claim", .observation, true, secondSign, "B"⟩
        for evidence in [first, first, second, { first with sign := -firstSign }, first, second] do
          let disposition := dispositionName (assess slot evidence)
          slot := update slot evidence
          IO.println s!"replay,{caseName},{kindName},{evidence.record},{evidence.sign},{disposition},{slot.support}"
