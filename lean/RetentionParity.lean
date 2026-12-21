import Retention

open Addressability Retention

def status : Verdict → String
  | .kept => "kept"
  | .unretained => "unretained"
  | .unknown => "unknown"

def coordinate (a : Address) : String := s!"{a.scope}/{a.handle}@{a.version}"

def describe (w : Witness) : String :=
  let steps := w.steps.map (fun edge => s!"{edge.slot} → {coordinate edge.target}")
  String.intercalate "|" (w.root.reason :: coordinate w.root.version :: steps)

def main : IO Unit :=
  for answer in cafeAnswers do
    IO.println (String.intercalate "\t" [answer.basis, coordinate answer.target, toString answer.coverage,
      status answer.verdict, String.intercalate ";" (answer.witnesses.map describe)])
