import Addressability

namespace BindingLifecycle
open Addressability

inductive Action where
  | commit | replace | pinTake | releaseTake | unplug
  deriving DecidableEq, BEq

structure Command where
  scope : String
  room : String
  slot : String
  actor : String
  id : String
  action : Action
  basis : Nat
  target : Address
  plug : Plug
  deriving DecidableEq

structure Take where
  target : Address
  active : Bool
  deriving DecidableEq, BEq

structure Snapshot where
  binding : Option Connection
  take : Option Take
  available : List Address
  deriving DecidableEq

structure Receipt where
  command : Command
  revision : Nat
  snapshot : Snapshot
  deriving DecidableEq

structure State where
  scope : String
  room : String
  slot : String
  owner : String
  revision : Nat
  coverage : Bool
  snapshot : Snapshot
  receipts : List Receipt
  deriving DecidableEq

structure Approval where
  issuer : String
  command : Command
  deriving DecidableEq

inductive Verdict where
  | committed | replayed | saveFailed | operationConflict | stale | unauthorized
  | unknownVersion | bindingRefused | takeRefused | coverageUnknown | inUse
  deriving DecidableEq

structure Result where
  verdict : Verdict
  state : State
  receipt : Option Receipt
  deriving DecidableEq

def installed (s : State) (target : Address) : Bool :=
  (s.snapshot.binding.map (·.target)) == some target

def pinned (s : State) (target : Address) : Bool :=
  s.snapshot.take == some ⟨target, true⟩

def planUnplug (s : State) (target : Address) : Except Verdict Snapshot :=
  if s.coverage = false then .error .coverageUnknown
  else if installed s target || pinned s target then .error .inUse
  else .ok { s.snapshot with available := s.snapshot.available.filter (· != target) }

def proposedBinding (s : State) (c : Command) : Except Verdict Connection :=
  let consumer : Address := ⟨s.scope, s.room, toString (s.revision + 1)⟩
  let socket : Socket := ⟨consumer, s.slot, s.owner, ⟨"AddressableAssetSocket/1", "room.furnishing", "asset"⟩, .retaining⟩
  let slotReady := if c.action = .commit then s.snapshot.binding.isNone
    else s.snapshot.binding.isSome && !installed s c.target
  -- Approval of the exact command is checked before planning a write.
  let grant : Grant := ⟨true, s.owner, c.actor, connection socket c.plug⟩
  match bind socket c.plug consumer c.actor (some grant) with
  | .bound conn =>
    if slotReady && conn.target == c.target then .ok conn
    else .error .bindingRefused
  | _ => .error .bindingRefused

def planBinding (s : State) (c : Command) : Except Verdict Snapshot :=
  (proposedBinding s c).map (fun conn => { s.snapshot with binding := some conn })

def plan (s : State) (c : Command) : Except Verdict Snapshot :=
  if !(c.target.exact && s.snapshot.available.contains c.target) then .error .unknownVersion
  else match c.action with
  | .commit | .replace => planBinding s c
  | .pinTake =>
    if installed s c.target && s.snapshot.take.isNone then
      .ok { s.snapshot with take := some ⟨c.target, true⟩ }
    else .error .takeRefused
  | .releaseTake =>
    if pinned s c.target then .ok { s.snapshot with take := some ⟨c.target, false⟩ }
    else .error .takeRefused
  | .unplug => planUnplug s c.target

def finish (s : State) (c : Command) (saved : Bool) (planned : Except Verdict Snapshot) : Result :=
  match planned with
  | .error reason => ⟨reason, s, none⟩
  | .ok next =>
    if saved then
      let receipt : Receipt := ⟨c, s.revision + 1, next⟩
      ⟨.committed, { s with revision := receipt.revision, snapshot := next, receipts := s.receipts ++ [receipt] }, some receipt⟩
    else ⟨.saveFailed, s, none⟩

def actorAndRoom (s : State) (c : Command) (actor : String) : Prop :=
  Sharing.named c.actor = true ∧ actor = c.actor ∧ c.scope = s.scope ∧ c.room = s.room ∧ c.slot = s.slot

instance (s : State) (c : Command) (actor : String) : Decidable (actorAndRoom s c actor) := by
  unfold actorAndRoom
  infer_instance

def run (s : State) (c : Command) (actor : String) (approval : Option Approval) (saved : Bool) : Result :=
  if ¬ actorAndRoom s c actor then ⟨.unauthorized, s, none⟩
  else match s.receipts.find? (fun r => r.command.id == c.id) with
  | some r => if r.command = c then ⟨.replayed, s, some r⟩ else ⟨.operationConflict, s, none⟩
  | none =>
    if Sharing.named c.id = false ∨ Sharing.named s.owner = false ∨ approval ≠ some ⟨s.owner, c⟩ then
      ⟨.unauthorized, s, none⟩
    else if c.basis ≠ s.revision ∨ s.revision ≥ 9007199254740991 then ⟨.stale, s, none⟩
    else finish s c saved (plan s c)

theorem save_failure_leaves_room_and_journal (s : State) (c : Command) (next : Snapshot) :
    finish s c false (.ok next) = ⟨.saveFailed, s, none⟩ := rfl

theorem successful_save_adds_exactly_one_receipt (s : State) (c : Command) (next : Snapshot) :
    let out := finish s c true (.ok next)
    let receipt : Receipt := ⟨c, s.revision + 1, next⟩
    out.state.revision = s.revision + 1 ∧ out.state.snapshot = receipt.snapshot ∧
      out.state.receipts = s.receipts ++ [receipt] ∧ out.receipt = some receipt := ⟨rfl, rfl, rfl, rfl⟩

theorem exact_retry_reads_original (s : State) (c : Command) (actor : String)
    (approval : Option Approval) (saved : Bool) (r : Receipt) (authority : actorAndRoom s c actor)
    (found : s.receipts.find? (fun entry => entry.command.id == c.id) = some r) (same : r.command = c) :
    run s c actor approval saved = ⟨.replayed, s, some r⟩ := by
  simp [run, authority, found, same]

theorem changed_retry_conflicts (s : State) (c : Command) (actor : String)
    (approval : Option Approval) (saved : Bool) (r : Receipt) (authority : actorAndRoom s c actor)
    (found : s.receipts.find? (fun entry => entry.command.id == c.id) = some r) (different : r.command ≠ c) :
    run s c actor approval saved = ⟨.operationConflict, s, none⟩ := by
  simp [run, authority, found, different]

theorem replacement_preserves_take (s : State) (c : Command) (next : Snapshot)
    (h : planBinding s c = .ok next) : next.take = s.snapshot.take := by
  unfold planBinding at h
  cases decision : proposedBinding s c with
  | error reason => simp [decision, Except.map] at h
  | ok conn =>
    simp [decision, Except.map] at h
    cases h
    rfl

theorem unknown_coverage_blocks_unplug (s : State) (target : Address) (h : s.coverage = false) :
    planUnplug s target = .error .coverageUnknown := by simp [planUnplug, h]

theorem active_pin_blocks_unplug (s : State) (target : Address) (coverage : s.coverage = true)
    (pin : pinned s target = true) : planUnplug s target = .error .inUse := by
  simp [planUnplug, coverage, pin]

theorem current_binding_blocks_unplug (s : State) (target : Address) (coverage : s.coverage = true)
    (inRoom : installed s target = true) : planUnplug s target = .error .inUse := by
  simp [planUnplug, coverage, inRoom]

theorem clear_unplug_changes_only_availability (s : State) (target : Address) (coverage : s.coverage = true)
    (outOfRoom : installed s target = false) (unpinned : pinned s target = false) :
    planUnplug s target = .ok { s.snapshot with available := s.snapshot.available.filter (· != target) } := by
  simp [planUnplug, coverage, outOfRoom, unpinned]

def original : Address := ⟨"sim-warehouse", "repair-cafe.espresso", "original"⟩
def replacement : Address := ⟨"sim-warehouse", "repair-cafe.espresso", "replacement"⟩

def initial (coverage : Bool) : State :=
  ⟨"repair-cafe", "room", "MACHINE-001", "room-owner", 0, coverage, ⟨none, none, [original, replacement]⟩, []⟩

def command (id : String) (action : Action) (basis : Nat) (target : Address) : Command :=
  ⟨"repair-cafe", "room", "MACHINE-001", "installer", id, action, basis, target,
    ⟨target, ⟨"AddressableAssetSocket/1", "room.furnishing", "asset"⟩⟩⟩

def save (s : State) (c : Command) (saved : Bool := true) (approved : Bool := true) : Result :=
  run s c "installer" (some ⟨if approved then "room-owner" else "other-owner", c⟩) saved

def cafe (coverage : Bool) : List Result :=
  let committed := save (initial coverage) (command "install" .commit 0 original)
  let pinned := save committed.state (command "pin" .pinTake 1 original)
  let change := command "replace" .replace 2 replacement
  let failed := save pinned.state change false
  let replaced := save failed.state change
  let retry := save replaced.state change false
  let conflict := save retry.state (command "replace" .unplug 3 original)
  let stale := save replaced.state (command "stale" .releaseTake 2 original)
  let blocked := save replaced.state (command "unplug-early" .unplug 3 original)
  let released := save blocked.state (command "release" .releaseTake 3 original)
  let unplug := command "unplug" .unplug 4 original
  let unauthorized := save released.state unplug true false
  let unplugged := save released.state unplug
  let liveBlocked := save unplugged.state (command "unplug-current" .unplug 5 replacement)
  [committed, pinned, failed, replaced, retry, conflict, stale, blocked, released, unauthorized, unplugged, liveBlocked]

theorem cafe_lifecycle_verdicts :
    (cafe true).map (·.verdict) = [.committed, .committed, .saveFailed, .committed, .replayed,
      .operationConflict, .stale, .inUse, .committed, .unauthorized, .committed, .inUse] := by decide

theorem cafe_unplug_preserves_history :
    let state := ((cafe true)[10]'(by decide)).state
    state.snapshot.available = [replacement] ∧ state.snapshot.take = some ⟨original, false⟩ ∧
    state.snapshot.binding.map (·.target) = some replacement ∧ state.receipts.length = 5 := by decide

end BindingLifecycle
