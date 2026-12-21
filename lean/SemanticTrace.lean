import Addressability

namespace SemanticTrace
open Addressability

inductive OutputKind where
  | relSelection | reviewReport
  deriving DecidableEq

structure Output where
  address : Address
  kind : OutputKind
  sources : List Address
  deriving DecidableEq

structure Declaration where
  request : Address
  requirement : String
  unit : Address
  definition : Address
  basis : Address
  meaning : String
  selector : String
  orientation : String
  outputs : List Output
  deriving DecidableEq

structure Origin where
  output : Address
  source : Address
  rule : String
  deriving DecidableEq

structure Verification where
  declaration : Declaration
  origins : List Origin
  checker : Address
  receipt : Address
  passed : Bool

structure Row where
  request : Address
  unit : Address
  definition : Address
  basis : Address
  output : Address
  source : Address
  rule : String
  verification : Address
  checker : Address
  deriving DecidableEq

def valid (d : Declaration) : Bool :=
  d.request.exact && d.unit.exact && d.definition.exact && d.basis.exact &&
  Sharing.named d.requirement && Sharing.named d.meaning && Sharing.named d.selector &&
  d.orientation == "requires-forward" && !d.outputs.isEmpty &&
  (d.outputs.map (·.address)).eraseDups.length == d.outputs.length &&
  d.outputs.all (fun output => output.address.exact && !output.sources.isEmpty &&
    output.sources.all Address.exact && output.sources.eraseDups.length == output.sources.length)

def covers (d : Declaration) (origins : List Origin) : Bool :=
  origins.length == (d.outputs.map (·.sources.length)).sum &&
  d.outputs.all (fun output => output.sources.all (fun source =>
    (origins.filter (fun origin => origin.output == output.address && origin.source == source &&
      Sharing.named origin.rule)).length == 1))

def verifies (d : Declaration) (origins : List Origin) (v : Verification) : Bool :=
  v.receipt.exact && v.checker.exact && v.passed &&
    decide (v.declaration = d) && decide (v.origins = origins)

inductive Verdict where
  | verified | invalidDeclaration | originMismatch | verificationMismatch
  deriving DecidableEq

structure Result where
  verdict : Verdict
  rows : List Row
  deriving DecidableEq

def qualify (d : Declaration) (origins : List Origin) (v : Verification) : Result :=
  if verifies d origins v then
    ⟨.verified, origins.map (fun o => ⟨d.request, d.unit, d.definition, d.basis, o.output, o.source, o.rule, v.receipt, v.checker⟩)⟩
  else ⟨.verificationMismatch, []⟩

def openTrace (d : Declaration) (origins : List Origin) (v : Option Verification) : Result :=
  if !valid d then ⟨.invalidDeclaration, []⟩
  else if !covers d origins then ⟨.originMismatch, []⟩
  else match v with
  | some receipt => qualify d origins receipt
  | none => ⟨.verificationMismatch, []⟩

def byRequest (rows : List Row) (key : Address) : List Row := rows.filter (fun row => decide (row.request = key))

def byOutput (rows : List Row) (key : Address) : List Row := rows.filter (fun row => decide (row.output = key))

theorem verified_requires_coverage (d : Declaration) (origins : List Origin) (v : Option Verification)
    (h : (openTrace d origins v).verdict = .verified) : valid d = true ∧ covers d origins = true := by
  unfold openTrace at h
  split at h
  · cases h
  next good =>
    split at h
    · cases h
    next complete => simpa using And.intro good complete

theorem changed_basis_refuses_verification (d : Declaration) (origins : List Origin) (v : Verification)
    (h : v.declaration.basis ≠ d.basis) : verifies d origins v = false := by
  have different : v.declaration ≠ d := fun same => h (congrArg Declaration.basis same)
  simp [verifies, different]

theorem changed_definition_refuses_verification (d : Declaration) (origins : List Origin) (v : Verification)
    (h : v.declaration.definition ≠ d.definition) : verifies d origins v = false := by
  have different : v.declaration ≠ d := fun same => h (congrArg Declaration.definition same)
  simp [verifies, different]

theorem changed_origin_refuses_verification (d : Declaration) (origins : List Origin) (v : Verification)
    (h : v.origins ≠ origins) : verifies d origins v = false := by
  simp [verifies, h]

theorem verified_rows_preserve_all_origins (d : Declaration) (origins : List Origin) (v : Verification)
    (h : (openTrace d origins (some v)).verdict = .verified) :
    (openTrace d origins (some v)).rows = origins.map
      (fun o => ⟨d.request, d.unit, d.definition, d.basis, o.output, o.source, o.rule, v.receipt, v.checker⟩) := by
  unfold openTrace at h ⊢
  split at h
  · cases h
  next good =>
    split at h
    · cases h
    next complete =>
      simp only [good, complete, if_false] at *
      unfold qualify at h ⊢
      split at h
      · rename_i accepted
        simp [accepted]
      · cases h

theorem request_to_output_round_trip (rows : List Row) (key : Address) (row : Row)
    (h : row ∈ byRequest rows key) : row ∈ byOutput rows row.output := by
  have original : row ∈ rows := (List.mem_filter.mp h).1
  simp [byOutput, original]

theorem output_to_request_round_trip (rows : List Row) (key : Address) (row : Row)
    (h : row ∈ byOutput rows key) : row ∈ byRequest rows row.request := by
  have original : row ∈ rows := (List.mem_filter.mp h).1
  simp [byRequest, original]

theorem different_version_does_not_match (rows : List Row) (key : Address) (row : Row)
    (h : key.version ≠ row.output.version) : row ∉ byOutput rows key := by
  have different : row.output ≠ key := fun same => h (congrArg Address.version same.symm)
  simp [byOutput, different]

def request : Address := ⟨"harborboard", "WB-SERIALIZER", "board-17"⟩
def unit : Address := ⟨"work-boards", "serializer-dependencies", "unit-1"⟩
def definition : Address := ⟨"authoring", "serializer-selection", "definition-1"⟩
def basis : Address := ⟨"rendering", "dependency-index", "fixture-1"⟩
def sourceContract : Address := ⟨"rendering", "contract/html-serialize-v1", "fact-1"⟩
def sourceModule : Address := ⟨"rendering", "module/algebra/html/html.serialize", "fact-1"⟩
def selection : Address := ⟨"work-boards", "serializer-selection.rel", "output-1"⟩
def review : Address := ⟨"work-boards", "serializer-review", "output-1"⟩

def workBoards : Declaration :=
  ⟨request, "Identify the Work Boards serializer contract and its implementation on the reviewed dependency index.",
    unit, definition, basis, "Which shared rendering definitions does Work Boards use?",
    "Work Boards AND (serializer contract OR serializer module)", "requires-forward",
    [⟨selection, .relSelection, [sourceContract, sourceModule]⟩, ⟨review, .reviewReport, [sourceContract, sourceModule]⟩]⟩

def sourceRows : List Origin :=
  [⟨selection, sourceContract, "select-contract"⟩, ⟨selection, sourceModule, "select-implementation"⟩,
   ⟨review, sourceContract, "explain-contract"⟩, ⟨review, sourceModule, "explain-implementation"⟩]

def verification : Verification :=
  ⟨workBoards, sourceRows, ⟨"verification", "trace-profile", "checker-1"⟩,
    ⟨"verification", "serializer-trace", "check-1"⟩, true⟩

theorem work_boards_review_has_both_origins :
    let checked := openTrace workBoards sourceRows (some verification)
    checked.verdict = .verified ∧ (byRequest checked.rows request).length = 4 ∧
      (byOutput checked.rows review).map (·.source) = [sourceContract, sourceModule] := by decide

end SemanticTrace
