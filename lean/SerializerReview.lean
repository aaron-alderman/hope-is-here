import SemanticTrace

namespace SerializerReview
open Addressability

structure Finding where
  id : String
  author : String
  value : String
  reason : String
  deriving DecidableEq

structure Objection where
  id : String
  author : String
  caseId : String
  finding : String
  basis : Address
  evidence : Address
  reason : String
  deriving DecidableEq

structure Dependant where
  id : String
  owner : String
  dependsOn : List String
  value : String
  deriving DecidableEq

structure Case where
  id : String
  basis : Address
  output : Address
  contractSource : Address
  moduleSource : Address
  serializer : Address
  consumer : Address
  connections : List Connection
  affected : List String
  original : Finding
  dependants : List Dependant
  deriving DecidableEq

structure Assignment where
  id : String
  reviewer : String
  caseId : String
  finding : String
  basis : Option Address
  active : Bool
  conflicted : List String

structure Correction where
  finding : Finding
  supersedes : String
  objection : String
  assignment : String
  evidence : Address
  deriving DecidableEq

structure Reassessment where
  id : String
  author : String
  decision : String
  correction : String
  before : String
  after : String
  evidence : Address
  reason : String
  deriving DecidableEq

structure State where
  context : Case
  objection : Option Objection
  correction : Option Correction
  reassessments : List Reassessment
  deriving DecidableEq

structure Evidence where
  trace : SemanticTrace.Result
  basis : Address
  connections : List Connection

inductive Verdict where
  | refused | filed | alreadyFiled | corrected | alreadyCorrected | reassessed | alreadyReassessed
  deriving DecidableEq, BEq

def file (s : State) (actor : String) (o : Objection) : Verdict × State :=
  let c := s.context
  let valid := Sharing.named actor && actor == o.author && c.affected.contains o.author &&
    o.caseId == c.id && o.finding == c.original.id && o.basis == c.basis &&
    Sharing.named o.id && o.id != c.original.id && Sharing.named o.reason && o.evidence.exact
  if valid && s.objection.isNone && s.correction.isNone then (.filed, { s with objection := some o })
  else if valid && decide (s.objection = some o) then (.alreadyFiled, s) else (.refused, s)

def independent (c : Case) (o : Objection) (a : Assignment) (actor : String) : Bool :=
  actor != c.original.author && actor != o.author && !a.conflicted.contains actor

def supports (c : Case) (o : Objection) (d : Correction) (evidence : Evidence) : Bool :=
  let observed := if (impact c.connections c.serializer).contains c.consumer then "affected" else "clear"
  let rows := SemanticTrace.byOutput evidence.trace.rows c.output
  let hasSource := fun source => rows.any (fun row => row.basis == c.basis && row.verification == o.evidence && row.source == source)
  decide (evidence.trace.verdict = .verified) && evidence.basis == c.basis &&
    decide (evidence.connections = c.connections) && hasSource c.contractSource && hasSource c.moduleSource &&
    d.evidence == o.evidence && d.finding.value == observed && observed != c.original.value

def admittedCorrection (c : Case) (o : Objection) (a : Assignment) (actor : String)
    (d : Correction) (evidence : Option Evidence) : Bool :=
  independent c o a actor && Sharing.named actor && actor == d.finding.author && actor == a.reviewer &&
    Sharing.named a.id && a.caseId == c.id && a.finding == c.original.id && a.basis == some c.basis && a.active &&
    Sharing.named d.finding.reason && d.objection == o.id && d.supersedes == c.original.id &&
    Sharing.named d.finding.id && !((c.original.id :: o.id :: c.dependants.map (·.id)).contains d.finding.id) &&
    d.assignment == a.id && (evidence.map (supports c o d)).getD false

def correct (s : State) (actor : String) (a : Assignment) (d : Correction) (evidence : Option Evidence) : Verdict × State :=
  match s.objection with
  | none => (.refused, s)
  | some o =>
    if admittedCorrection s.context o a actor d evidence then
      if s.correction.isNone then (.corrected, { s with correction := some d })
      else if s.correction = some d then (.alreadyCorrected, s) else (.refused, s)
    else (.refused, s)

theorem original_author_cannot_correct (s : State) (a : Assignment) (d : Correction) (evidence : Option Evidence) :
    correct s s.context.original.author a d evidence = (.refused, s) := by
  cases h : s.objection <;> simp [correct, h, admittedCorrection, independent]

theorem objector_cannot_correct (s : State) (o : Objection) (a : Assignment) (d : Correction)
    (evidence : Option Evidence) (h : s.objection = some o) : correct s o.author a d evidence = (.refused, s) := by
  simp [correct, h, admittedCorrection, independent]

theorem correction_preserves_case_objection_and_reassessments (s : State) (actor : String)
    (a : Assignment) (d : Correction) (evidence : Option Evidence) :
    let after := (correct s actor a d evidence).2
    after.context = s.context ∧ after.objection = s.objection ∧ after.reassessments = s.reassessments := by
  unfold correct
  split
  · simp
  · split
    · split
      · simp
      · split <;> simp
    · simp

inductive Status where
  | unaffected | reopened | confirmed | changed
  deriving DecidableEq, BEq

structure Row where
  record : Dependant
  reopened : Bool
  status : Status
  current : String
  reassessment : Option Reassessment

def reached (roots : List String) (dependants : List Dependant) : List String :=
  dependants.foldl (fun known _ => dependants.foldl (fun seen item =>
    if item.dependsOn.any seen.contains && !seen.contains item.id then seen ++ [item.id] else seen) known) roots

def describe (d : Dependant) (openForReview : Bool) (review : Option Reassessment) : Row :=
  if openForReview then match review with
    | some r => ⟨d, true, if r.after = d.value then .confirmed else .changed, r.after, some r⟩
    | none => ⟨d, true, .reopened, d.value, none⟩
  else ⟨d, false, .unaffected, d.value, none⟩

def status (s : State) : List Row :=
  let affected := reached ((s.correction.map (fun d => [d.supersedes])).getD []) s.context.dependants
  s.context.dependants.map (fun item => describe item (affected.contains item.id)
    (s.reassessments.find? (fun note => note.decision == item.id)))

theorem reopening_keeps_prior_value (d : Dependant) :
    (describe d true none).status = .reopened ∧ (describe d true none).current = d.value := ⟨rfl, rfl⟩

theorem change_requires_recorded_reassessment (d : Dependant) (openForReview : Bool) (review : Option Reassessment)
    (h : (describe d openForReview review).status = .changed) :
    ∃ r, review = some r ∧ r.after ≠ d.value ∧ (describe d openForReview review).current = r.after := by
  cases openForReview
  · cases h
  · cases review with
    | none => cases h
    | some r =>
      by_cases same : r.after = d.value
      · simp [describe, same] at h
      · exact ⟨r, rfl, same, rfl⟩

def reassess (s : State) (actor : String) (d : Reassessment) : Verdict × State :=
  match (status s).find? (fun row => row.record.id == d.decision), s.correction with
  | some row, some correction =>
    let valid := row.reopened && Sharing.named actor && actor == row.record.owner && d.author == actor &&
      Sharing.named d.id && d.correction == correction.finding.id && d.before == row.record.value &&
      Sharing.named d.after && Sharing.named d.reason && d.evidence.exact
    let prior := s.reassessments.find? (fun r => r.id == d.id)
    if valid && prior.isNone && row.reassessment.isNone then
      (.reassessed, { s with reassessments := s.reassessments ++ [d] })
    else if valid && decide (prior = some d) then (.alreadyReassessed, s) else (.refused, s)
  | _, _ => (.refused, s)

def initialCase : Case :=
  ⟨"WB-SERIALIZER-REVIEW", SemanticTrace.basis, SemanticTrace.review, SemanticTrace.sourceContract,
    SemanticTrace.sourceModule, serializer, harbor, indirect, ["harborboard-maintainer"],
    ⟨"finding-direct-link", "original-reviewer", "clear", "The direct link is gone, so Harborboard is clear of serializer impact."⟩,
    [⟨"rollout", "rollout-owner", ["harborboard"], "hold-for-qa"⟩,
     ⟨"harborboard", "harborboard-maintainer", ["finding-direct-link"], "skip-recheck"⟩,
     ⟨"browser", "workgarden-maintainer", ["finding-direct-link"], "no-follow-up"⟩,
     ⟨"linux", "linux-maintainer", [], "continue"⟩]⟩

def initial : State := ⟨initialCase, none, none, []⟩
def objection : Objection :=
  ⟨"objection-indirect-path", "harborboard-maintainer", initialCase.id, initialCase.original.id,
    initialCase.basis, SemanticTrace.verification.receipt, "Harborboard still uses the serializer through its contract."⟩
def checked : Evidence :=
  ⟨SemanticTrace.openTrace SemanticTrace.workBoards SemanticTrace.sourceRows (some SemanticTrace.verification),
    initialCase.basis, initialCase.connections⟩
def assignment : Assignment := ⟨"assignment-1", "assigned-reviewer", initialCase.id, initialCase.original.id,
  some initialCase.basis, true, []⟩
def correction : Correction :=
  ⟨⟨"finding-indirect-path", "assigned-reviewer", "affected", "The verified contract-to-module path still reaches Harborboard."⟩,
    initialCase.original.id, objection.id, assignment.id, objection.evidence⟩
def harborReview : Reassessment :=
  ⟨"review-harborboard", "harborboard-maintainer", "harborboard", correction.finding.id, "skip-recheck", "rerun-required",
    ⟨"verification", "harborboard-recheck", "local-1"⟩, "The indirect dependency puts Harborboard back in the recheck set."⟩
def rolloutReview : Reassessment :=
  ⟨"review-rollout", "rollout-owner", "rollout", correction.finding.id, "hold-for-qa", "hold-for-qa",
    ⟨"verification", "rollout-reassessment", "local-1"⟩, "The existing QA hold still covers the required recheck."⟩

def filed : Verdict × State := file initial objection.author objection
def corrected : Verdict × State := correct filed.2 correction.finding.author assignment correction (some checked)
def harborReviewed : Verdict × State := reassess corrected.2 harborReview.author harborReview
def reviewed : Verdict × State := reassess harborReviewed.2 rolloutReview.author rolloutReview

theorem work_boards_reopens_and_tracks_outcomes :
    filed.1 = .filed ∧ corrected.1 = .corrected ∧ reviewed.1 = .reassessed ∧
    (status corrected.2).map (·.status) = [.reopened, .reopened, .reopened, .unaffected] ∧
    (status reviewed.2).map (·.status) = [.confirmed, .changed, .reopened, .unaffected] ∧
    (status reviewed.2).map (·.current) = ["hold-for-qa", "rerun-required", "no-follow-up", "continue"] := by decide

end SerializerReview
