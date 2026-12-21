import Addressability

namespace CollectionAdapters
open Addressability

inductive Shape where
  | claimipedia | worldwright | harborboard | simMuseum
  deriving DecidableEq, BEq

inductive Operation where
  | inventory | ordered
  deriving DecidableEq, BEq

structure Contract where
  name : String
  version : String
  allowsEmpty : Bool
  ordered : Bool
  deriving DecidableEq

def Contract.valid (c : Contract) : Bool :=
  c.name == "AddressableCollection" && Sharing.named c.version && c.version != "latest"

structure SourceRow where
  predicate : String
  start : Address
  finish : Address
  ordinal : Option Int
  origin : Address
  deriving DecidableEq

structure Entry where
  member : Address
  ordinal : Option Int
  source : SourceRow
  deriving DecidableEq

def predicateFor : Shape → String
  | .claimipedia => "member of"
  | .worldwright => "S.Content"
  | .harborboard => "catalogueEntry"
  | .simMuseum => "parent/child"

def collectionOf (shape : Shape) (row : SourceRow) : Address :=
  if shape = .claimipedia then row.finish else row.start

def orient (shape : Shape) (row : SourceRow) : Entry :=
  ⟨if shape = .claimipedia then row.start else row.finish,
    if shape = .simMuseum then row.ordinal else none, row⟩

def unique [BEq α] (values : List α) : Bool := values.eraseDups.length == values.length

def validRows (shape : Shape) (collection : Address) (rows : List SourceRow) (c : Contract) : Bool :=
  let members := (rows.map (orient shape)).map (·.member)
  (c.allowsEmpty || !rows.isEmpty) && unique members && unique (rows.map (·.origin)) &&
  rows.all (fun row => (orient shape row).member.exact && row.origin.exact &&
    collectionOf shape row == collection && row.predicate == predicateFor shape)

def validOrdinal : Option Int → Bool
  | none => false
  | some value => decide (1 ≤ value ∧ value ≤ 9007199254740991)

def hasOrder (shape : Shape) (entries : List Entry) : Bool :=
  let ordinals := entries.map (·.ordinal)
  shape == .simMuseum && ordinals.all validOrdinal && unique ordinals

inductive Fit where
  | adapted | invalidRequest | invalidMembership | contractHasNoOrder | orderUnverified
  deriving DecidableEq

structure Projection where
  verdict : Fit
  members : List Entry
  deriving DecidableEq

def insertOrdinal (entry : Entry) : List Entry → List Entry
  | [] => [entry]
  | head :: tail =>
    if entry.ordinal.getD 0 ≤ head.ordinal.getD 0 then entry :: head :: tail
    else head :: insertOrdinal entry tail

def adapt (shape : Shape) (collection : Address) (rows : List SourceRow) (c : Contract) (op : Operation) : Projection :=
  let entries := rows.map (orient shape)
  if !(c.valid && collection.exact) then ⟨.invalidRequest, []⟩
  else if !validRows shape collection rows c then ⟨.invalidMembership, []⟩
  else match op with
  | .inventory => ⟨.adapted, entries.map (fun entry => { entry with ordinal := none })⟩
  | .ordered => if !c.ordered then ⟨.contractHasNoOrder, []⟩
    else if !hasOrder shape entries then ⟨.orderUnverified, []⟩
    else ⟨.adapted, entries.foldl (fun sorted entry => insertOrdinal entry sorted) []⟩

theorem inventory_has_no_order_promise (shape : Shape) (collection : Address) (rows : List SourceRow)
    (c : Contract) (entry : Entry) (h : entry ∈ (adapt shape collection rows c .inventory).members) :
    entry.ordinal = none := by
  simp only [adapt] at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rcases List.mem_map.mp h with ⟨_, _, equality⟩
      rw [← equality]

theorem ordered_fit_requires_declared_unique_ordinals (shape : Shape) (collection : Address)
    (rows : List SourceRow) (c : Contract) (h : (adapt shape collection rows c .ordered).verdict = .adapted) :
    c.ordered = true ∧ hasOrder shape (rows.map (orient shape)) = true := by
  simp only [adapt] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      next ordered =>
        split at h
        · cases h
        next ordinals => simp_all

theorem reverse_membership_preserves_source (row : SourceRow) :
    collectionOf .claimipedia row = row.finish ∧ (orient .claimipedia row).member = row.start ∧
    (orient .claimipedia row).source = row := by simp [collectionOf, orient]

inductive Change where
  | invalidContract | unchanged | newVersionRequired | breakingChange | equivalentVersion | compatibleExtension
  deriving DecidableEq, BEq

def evolve (prior candidate : Contract) : Change :=
  if !(prior.valid && candidate.valid) then .invalidContract
  else if prior.version = candidate.version then
    if prior.allowsEmpty == candidate.allowsEmpty && prior.ordered == candidate.ordered
    then .unchanged else .newVersionRequired
  else if !(prior.allowsEmpty == candidate.allowsEmpty && (!prior.ordered || candidate.ordered)) then .breakingChange
  else if prior.ordered == candidate.ordered then .equivalentVersion else .compatibleExtension

theorem changed_promise_cannot_reuse_version (prior candidate : Contract)
    (valid : (prior.valid && candidate.valid) = true) (same : prior.version = candidate.version)
    (changed : (prior.allowsEmpty == candidate.allowsEmpty && prior.ordered == candidate.ordered) = false) :
    evolve prior candidate = .newVersionRequired := by simp [evolve, valid, same, changed]

theorem compatible_extension_preserves_inventory (prior candidate : Contract)
    (h : evolve prior candidate = .compatibleExtension) : prior.allowsEmpty = candidate.allowsEmpty := by
  unfold evolve at h
  split at h
  · cases h
  · split at h
    · split at h <;> cases h
    · split at h
      · cases h
      next compatible => simp_all

structure Approval where
  consumer : Address
  prior : Contract
  candidate : Contract
  operation : Operation
  deriving DecidableEq

structure Migration where
  receipt : Address
  binding : Approval

inductive Adoption where
  | invalidContract | newVersionRequired | pinned | approvalRequired | fitRefused | migrationRequired | adopted
  deriving DecidableEq, BEq

def decideAdoption (change : Change) (approved : Bool) (fit : Fit) (migrated : Bool) : Adoption :=
  if change = .invalidContract then .invalidContract
  else if change = .newVersionRequired then .newVersionRequired
  else if change = .unchanged then .pinned
  else if !approved then .approvalRequired
  else if fit ≠ .adapted then .fitRefused
  else if change = .breakingChange ∧ migrated = false then .migrationRequired
  else .adopted

def adopt (binding : Approval) (approval : Option Approval) (migration : Option Migration) (fit : Fit) : Adoption × Contract :=
  let approved := binding.consumer.exact && decide (approval = some binding)
  let migrated := match migration with
    | some note => note.receipt.exact && decide (note.binding = binding)
    | none => false
  let verdict := decideAdoption (evolve binding.prior binding.candidate) approved fit migrated
  (verdict, if verdict = .adopted then binding.candidate else binding.prior)

theorem unapproved_consumer_stays_pinned (binding : Approval) (migration : Option Migration) (fit : Fit) :
    (adopt binding none migration fit).2 = binding.prior := by
  unfold adopt
  cases h : evolve binding.prior binding.candidate <;> simp [h, decideAdoption]

theorem breaking_version_requires_migration (binding : Approval) (fit : Fit)
    (h : evolve binding.prior binding.candidate = .breakingChange)
    (consumer : binding.consumer.exact = true) (usable : fit = .adapted) :
    adopt binding (some binding) none fit = (.migrationRequired, binding.prior) := by
  simp [adopt, decideAdoption, h, consumer, usable]

def contract (version : String) : Contract := ⟨"AddressableCollection", version, version != "3", version != "1"⟩

def shapeName : Shape → String
  | .claimipedia => "claimipedia"
  | .worldwright => "worldwright"
  | .harborboard => "harborboard"
  | .simMuseum => "sim-museum"

def sample (shape : Shape) (variant : String := "normal") : Address × List SourceRow :=
  let scope := shapeName shape
  let collection : Address := ⟨scope, (match shape with
    | .claimipedia => "claims" | .worldwright => "story" | .harborboard => "release-catalogue" | .simMuseum => "exhibits"), "collection-1"⟩
  let names := match shape with
    | .claimipedia => ["claim-17", "claim-22"] | .worldwright => ["arrival", "review"]
    | .harborboard => ["queue", "evidence"] | .simMuseum => ["Harbour", "Estuary"]
  let rows := names.map fun name =>
    let member : Address := ⟨scope, name, "member-1"⟩
    let origin : Address := ⟨scope, "fact-" ++ name, "source-1"⟩
    let rank := if shape ≠ .simMuseum ∨ variant = "missing-order" then none
      else some (if variant = "duplicate-order" ∨ name = "Estuary" then 10 else if variant = "invalid-order" then -1 else 20)
    if shape = .claimipedia ∧ variant ≠ "wrong-direction" then ⟨predicateFor shape, member, collection, rank, origin⟩
    else ⟨predicateFor shape, collection, member, rank, origin⟩
  (collection, if variant = "empty" then [] else if variant = "duplicate-member" then rows ++ rows.take 1 else rows)

def fit (shape : Shape) (version : String) (op : Operation) (variant : String := "normal") : Projection :=
  let (collection, rows) := sample shape variant
  adapt shape collection rows (contract version) op

def sampleAdoption (shape : Shape) (version : String) (op : Operation) (mode : String) : Adoption × Contract :=
  let binding : Approval := ⟨⟨"portfolio", "exhibit-browser", "consumer-1"⟩, contract "1", contract version, op⟩
  let migration := if mode = "migration" || mode == "wrong-migration" then
    some (Migration.mk ⟨"portfolio", "collection-migration", "receipt-1"⟩
      (if mode = "wrong-migration" then { binding with operation := .ordered } else binding))
    else none
  adopt binding (if mode = "none" then none else some binding) migration (fit shape version op).verdict

theorem four_inventories_one_explicit_order :
    ([Shape.claimipedia, .worldwright, .harborboard, .simMuseum].map (fun s => (fit s "1" .inventory).verdict)) =
      [.adapted, .adapted, .adapted, .adapted] ∧
    ([Shape.claimipedia, .worldwright, .harborboard, .simMuseum].map (fun s => (fit s "2" .ordered).verdict)) =
      [.orderUnverified, .orderUnverified, .orderUnverified, .adapted] ∧
    ((fit .simMuseum "2" .ordered).members.map (fun member => (member.member.handle, member.ordinal))) =
      [("Estuary", some 10), ("Harbour", some 20)] := by decide

end CollectionAdapters
