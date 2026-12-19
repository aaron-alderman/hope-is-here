import Frontier

open Frontier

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
            let slot : Slot := ⟨"claim", kind, 0, ["premise"]⟩
            let evidence : Evidence := ⟨target, type, documented, sign⟩
            let disposition := match assess slot evidence with
              | .recordedObservation => "recorded-observation"
              | .pendingVerification => "pending-verification"
              | .refused => "refused"
              | .unrelated => "unrelated"
            IO.println s!"{kindName},{typeName},{target},{documented},{sign},{disposition},{(update slot evidence).support}"
