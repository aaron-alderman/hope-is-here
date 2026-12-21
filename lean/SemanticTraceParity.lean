import SemanticTrace

open Addressability SemanticTrace

def describeVerdict : Verdict → String
  | .verified => "verified"
  | .invalidDeclaration => "invalid-declaration"
  | .originMismatch => "origin-mismatch"
  | .verificationMismatch => "verification-mismatch"

def encodeAddress (a : Address) : String := s!"{a.scope}/{a.handle}@{a.version}"

def describeRow (r : Row) : String :=
  String.intercalate "|" ([r.request, r.unit, r.definition, r.basis, r.output, r.source, r.verification, r.checker].map encodeAddress ++ [r.rule])

def main : IO Unit := do
  let missing := sourceRows.filter (fun r => r.rule != "explain-implementation")
  let first : Origin := ⟨selection, sourceContract, "select-contract"⟩
  let duplicate := sourceRows ++ [first]
  let alternateRule := { first with rule := "different-rule" } :: sourceRows.drop 1
  let exact := openTrace workBoards sourceRows (some verification)
  let cases := [
    ("exact", exact, request, review),
    ("missing-source", openTrace workBoards missing (some { verification with origins := missing }), request, review),
    ("duplicate-source", openTrace workBoards duplicate (some { verification with origins := duplicate }), request, review),
    ("changed-rule", openTrace workBoards sourceRows (some { verification with origins := alternateRule }), request, review),
    ("changed-unit", openTrace { workBoards with unit := { unit with version := "unit-2" } } sourceRows (some verification), request, review),
    ("missing-request", openTrace { workBoards with request := ⟨"", "", ""⟩ } sourceRows (some verification), request, review),
    ("wrong-orientation", openTrace { workBoards with orientation := "requires-backward" } sourceRows (some verification), request, review),
    ("no-verification", openTrace workBoards sourceRows none, request, review),
    ("failed-verification", openTrace workBoards sourceRows (some { verification with passed := false }), request, review),
    ("wrong-scope", exact, { request with scope := "other-board" }, review),
    ("changed-request", exact, { request with version := "board-18" }, review),
    ("changed-output", exact, request, { review with version := "output-2" }),
    ("changed-definition", openTrace { workBoards with definition := { definition with version := "definition-2" } } sourceRows (some verification), request, review),
    ("changed-basis", openTrace { workBoards with basis := { basis with version := "fixture-2" } } sourceRows (some verification), request, review)]
  for (name, result, req, out) in cases do
    let forward := String.intercalate ";" ((byRequest result.rows req).map describeRow)
    let reverse := String.intercalate ";" ((byOutput result.rows out).map describeRow)
    IO.println (String.intercalate "\t" [name, describeVerdict result.verdict, forward, reverse])
