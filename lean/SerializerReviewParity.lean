import SerializerReview

open SerializerReview

def verdictText : Verdict → String
  | .refused => "refused" | .filed => "filed" | .alreadyFiled => "already-filed"
  | .corrected => "corrected" | .alreadyCorrected => "already-corrected"
  | .reassessed => "reassessed" | .alreadyReassessed => "already-reassessed"

def statusText : Status → String
  | .unaffected => "unaffected" | .reopened => "reopened" | .confirmed => "confirmed" | .changed => "changed"

def describeRow (stage : String) (row : Row) : String :=
  String.intercalate "\t" [stage, row.record.id, toString row.reopened, statusText row.status,
    row.record.value, row.current, (row.reassessment.map (·.id)).getD "-"]

def main : IO Unit := do
  let proposed := fun actor => { correction with finding := { correction.finding with author := actor } }
  let tryCorrection := fun a d evidence => (correct filed.2 a.reviewer a d evidence).1
  let checks := [
    ("filed", filed.1), ("wrongFiling", (file initial "other-reader" objection).1), ("corrected", corrected.1),
    ("retry", (correct corrected.2 correction.finding.author assignment correction (some checked)).1),
    ("author", tryCorrection { assignment with reviewer := initialCase.original.author } (proposed initialCase.original.author) (some checked)),
    ("objector", tryCorrection { assignment with reviewer := objection.author } (proposed objection.author) (some checked)),
    ("wrong-basis", tryCorrection { assignment with basis := none } correction (some checked)),
    ("expired", tryCorrection { assignment with active := false } correction (some checked)),
    ("conflict", tryCorrection { assignment with conflicted := [assignment.reviewer] } correction (some checked)),
    ("missing-evidence", tryCorrection assignment correction none),
    ("wrong-graph", tryCorrection assignment correction (some { checked with connections := [] })),
    ("early", (reassess filed.2 harborReview.author harborReview).1),
    ("wrongOwner", (reassess corrected.2 assignment.reviewer { harborReview with author := assignment.reviewer }).1),
    ("stale", (reassess corrected.2 harborReview.author { harborReview with correction := "earlier-finding" }).1),
    ("harbor", harborReviewed.1), ("reviewRetry", (reassess harborReviewed.2 harborReview.author harborReview).1),
    ("final", reviewed.1)]
  for (key, result) in checks do
    IO.println s!"{key}\t{verdictText result}"
  for row in status corrected.2 do IO.println (describeRow "reopened" row)
  for row in status reviewed.2 do IO.println (describeRow "reviewed" row)
