namespace Care

structure Scope where
  actor : String
  recipient : String
  context : String
  deriving DecidableEq

def Scope.named (s : Scope) : Bool :=
  s.actor != "" && s.recipient != "" && s.context != "" && s.actor != s.recipient

structure Observation where
  scope : Scope
  id : String
  witness : String
  outcomeVerified : Bool
  optionsPreserved : Bool
  consequencesOwned : Bool
  recipientAccepted : Bool

structure Trust where
  scope : Scope
  credits : Nat
  seen : List String

def eligible (s : Trust) (e : Observation) : Bool :=
  decide (e.scope = s.scope) && s.scope.named &&
    (e.witness != "" && e.witness != e.scope.actor) &&
    (e.id != "" && !s.seen.contains e.id) &&
    e.outcomeVerified && e.optionsPreserved && e.consequencesOwned && e.recipientAccepted

def record (s : Trust) (e : Observation) : Trust :=
  if eligible s e then
    { s with credits := s.credits + 1, seen := s.seen ++ [e.id] }
  else s

theorem admitted_care_earns_one (s : Trust) (e : Observation) (h : eligible s e = true) :
    (record s e).credits = s.credits + 1 := by
  simp [record, h]

theorem outside_scope_earns_nothing (s : Trust) (e : Observation) (h : e.scope ≠ s.scope) :
    record s e = s := by
  simp [record, eligible, h]

theorem no_credit_without_acceptance (s : Trust) (e : Observation) (h : e.recipientAccepted = false) :
    record s e = s := by
  simp [record, eligible, h]

theorem self_witness_earns_nothing (s : Trust) (e : Observation) (h : e.witness = e.scope.actor) :
    record s e = s := by
  simp [record, eligible, h]

theorem replay_earns_nothing (s : Trust) (e : Observation) (h : s.seen.contains e.id = true) :
    record s e = s := by
  have hm : e.id ∈ s.seen := by simpa using h
  simp [record, eligible, hm]

theorem same_receipt_twice (s : Trust) (e : Observation) :
    record (record s e) e = record s e := by
  cases h : eligible s e
  · have hz : record s e = s := by simp [record, h]
    simp only [hz]
  · apply replay_earns_nothing
    simp [record, h]

structure Handover where
  actor : String
  witness : String
  task : String
  observedTask : String
  inspected : Bool
  operated : Bool
  maintained : Bool
  recovered : Bool
  originatingAIAbsent : Bool
  necessarySupportRetained : Bool
  recipientAccepted : Bool

def withdraw (h : Handover) : Bool :=
  (h.inspected && h.operated && h.maintained && h.recovered) &&
  (h.originatingAIAbsent && h.necessarySupportRetained) &&
  (h.actor != "" && h.witness != "" && h.witness != h.actor && h.task != "" && h.task == h.observedTask) &&
  h.recipientAccepted

theorem withdrawal_requires_demonstration (h : Handover) (ok : withdraw h = true) :
    h.inspected = true ∧ h.operated = true ∧ h.maintained = true ∧ h.recovered = true ∧
    h.originatingAIAbsent = true ∧ h.necessarySupportRetained = true ∧ h.recipientAccepted = true := by
  simp only [withdraw, Bool.and_eq_true] at ok
  exact ⟨ok.1.1.1.1.1.1, ok.1.1.1.1.1.2, ok.1.1.1.1.2, ok.1.1.1.2,
    ok.1.1.2.1, ok.1.1.2.2, ok.2⟩

theorem withdrawal_requires_same_task (h : Handover) (ok : withdraw h = true) :
    h.task = h.observedTask := by
  simp only [withdraw, Bool.and_eq_true, beq_iff_eq] at ok
  exact ok.1.2.2

structure Identity where
  claimant : String
  recordedSubject : String
  commitment : String
  recordedCommitment : String
  observedCommitment : String
  witness : String
  freshObservation : Bool

def admitIdentity (i : Identity) : Bool :=
  (i.claimant != "" && i.claimant == i.recordedSubject) &&
  (i.commitment != "" && i.commitment == i.recordedCommitment && i.commitment == i.observedCommitment) &&
  (i.witness != "" && i.witness != i.claimant && i.freshObservation)

theorem identity_refuses_self_attestation (i : Identity) (h : i.witness = i.claimant) :
    admitIdentity i = false := by
  simp [admitIdentity, h]

theorem identity_requires_continuity (i : Identity) (ok : admitIdentity i = true) :
    i.claimant = i.recordedSubject ∧ i.commitment = i.recordedCommitment ∧
    i.commitment = i.observedCommitment ∧
    i.freshObservation = true := by
  simp only [admitIdentity, Bool.and_eq_true, beq_iff_eq] at ok
  exact ⟨ok.1.1.2, ok.1.2.1.2, ok.1.2.2, ok.2.2⟩

inductive Capacity
  | unable | learning | ready
  deriving DecidableEq

inductive Burden
  | ordinary | unfairTransfer | unnecessary
  deriving DecidableEq

inductive Response
  | parentCarries | carryTogether | supportedAttempt | childCarries | intervene | remove
  deriving DecidableEq

structure Safeguards where
  affectedNeedsConsidered : Bool
  protectedRefusalPreserved : Bool
  withinRole : Bool
  servesAffected : Bool
  preservesAgency : Bool

def fits (capacity : Capacity) (burden : Burden) (response : Response) : Bool :=
  match burden, capacity with
  | .ordinary, .unable => response == .parentCarries
  | .ordinary, .learning => response == .carryTogether || response == .supportedAttempt
  | .ordinary, .ready => response == .childCarries || response == .supportedAttempt
  | .unfairTransfer, _ => response == .intervene
  | .unnecessary, _ => response == .remove

def permits (checks : Safeguards) (capacity : Capacity) (burden : Burden) (response : Response) : Bool :=
  fits capacity burden response && checks.affectedNeedsConsidered &&
    checks.protectedRefusalPreserved && checks.withinRole && checks.servesAffected && checks.preservesAgency

def fixtureSafeguards : Safeguards := ⟨true, true, true, true, true⟩

theorem learning_allows_two_distinct_responses :
    ∃ a b : Response, a ≠ b ∧ permits fixtureSafeguards .learning .ordinary a = true ∧
      permits fixtureSafeguards .learning .ordinary b = true := by
  exact ⟨.carryTogether, .supportedAttempt, fun h => Response.noConfusion h, rfl, rfl⟩

theorem capacity_changes_responsible_help :
    permits fixtureSafeguards .unable .ordinary .parentCarries = true ∧
    permits fixtureSafeguards .learning .ordinary .parentCarries = false ∧
    permits fixtureSafeguards .learning .ordinary .childCarries = false ∧
    permits fixtureSafeguards .ready .ordinary .childCarries = true := by decide

theorem protected_refusal_blocks_help (s : Safeguards) (c : Capacity) (b : Burden) (a : Response)
    (h : s.protectedRefusalPreserved = false) : permits s c b a = false := by
  simp [permits, h]

theorem authority_outside_role_blocks_help (s : Safeguards) (c : Capacity) (b : Burden) (a : Response)
    (h : s.withinRole = false) : permits s c b a = false := by
  simp [permits, h]

theorem loss_of_agency_blocks_help (s : Safeguards) (c : Capacity) (b : Burden) (a : Response)
    (h : s.preservesAgency = false) : permits s c b a = false := by
  simp [permits, h]

end Care
