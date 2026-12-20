import Sharing

namespace Addressability

structure Address where
  scope : String
  handle : String
  version : String
  deriving DecidableEq, BEq

def Address.exact (a : Address) : Bool :=
  Sharing.named a.scope && Sharing.named a.handle && Sharing.named a.version && a.version != "latest"

inductive Effect where
  | observing | retaining
  deriving DecidableEq, BEq

structure Interface where
  contract : String
  role : String
  kind : String
  deriving DecidableEq, BEq

structure Socket where
  consumer : Address
  slot : String
  owner : String
  signature : Interface
  effect : Effect

structure Plug where
  target : Address
  signature : Interface
  deriving DecidableEq

structure Connection where
  consumer : Address
  target : Address
  slot : String
  signature : Interface
  effect : Effect
  deriving DecidableEq, BEq

structure Grant where
  approved : Bool
  issuer : String
  actor : String
  connection : Connection
  deriving DecidableEq

def connection (s : Socket) (p : Plug) : Connection :=
  ⟨s.consumer, p.target, s.slot, s.signature, s.effect⟩

def fits (s : Socket) (p : Plug) : Prop :=
  Sharing.named s.slot = true ∧ Sharing.named s.signature.contract = true ∧
  Sharing.named s.signature.role = true ∧ Sharing.named s.signature.kind = true ∧
  s.signature = p.signature

instance (s : Socket) (p : Plug) : Decidable (fits s p) := by
  unfold fits
  infer_instance

def authorized (s : Socket) (p : Plug) (actor : String) (g : Option Grant) : Prop :=
  Sharing.named s.owner = true ∧ Sharing.named actor = true ∧
    g = some ⟨true, s.owner, actor, connection s p⟩

instance (s : Socket) (p : Plug) (actor : String) (g : Option Grant) : Decidable (authorized s p actor g) := by
  unfold authorized
  infer_instance

inductive Decision where
  | inexact | incompatible | stale | unauthorized | bound (record : Connection)
  deriving DecidableEq, BEq

def bind (s : Socket) (p : Plug) (current : Address) (actor : String) (g : Option Grant) : Decision :=
  if s.consumer.exact ≠ true ∨ p.target.exact ≠ true then .inexact
  else if ¬ fits s p then .incompatible
  else if current ≠ s.consumer then .stale
  else if authorized s p actor g then .bound (connection s p)
  else .unauthorized

theorem bound_requires_exact_fit_current_authority (s : Socket) (p : Plug) (current : Address)
    (actor : String) (g : Option Grant) (record : Connection)
    (h : bind s p current actor g = .bound record) :
    s.consumer.exact = true ∧ p.target.exact = true ∧ fits s p ∧ current = s.consumer ∧
      authorized s p actor g ∧ record = connection s p := by
  unfold bind at h
  split at h
  · cases h
  next exactAddresses =>
    split at h
    · cases h
    next compatible =>
      split at h
      · cases h
      next fresh =>
        split at h
        · rename_i grant
          cases h
          exact ⟨by simpa using fun bad => exactAddresses (Or.inl bad),
            by simpa using fun bad => exactAddresses (Or.inr bad),
            Decidable.byContradiction compatible, Decidable.byContradiction fresh, grant, rfl⟩
        · cases h

theorem latest_cannot_bind (s : Socket) (p : Plug) (current : Address) (actor : String)
    (g : Option Grant) (h : p.target.version = "latest") : bind s p current actor g = .inexact := by
  simp [bind, Address.exact, h]

theorem no_grant_cannot_bind (s : Socket) (p : Plug) (current : Address) (actor : String)
    (record : Connection) : bind s p current actor none ≠ .bound record := by
  intro h
  have auth := (bound_requires_exact_fit_current_authority s p current actor none record h).2.2.2.2.1
  simp [authorized] at auth

theorem changed_version_needs_new_grant (s : Socket) (p replacement : Plug) (current : Address)
    (actor : String) (record : Connection) (h : p.target.version ≠ replacement.target.version) :
    bind s replacement current actor (some ⟨true, s.owner, actor, connection s p⟩) ≠ .bound record := by
  intro bound
  have auth := (bound_requires_exact_fit_current_authority s replacement current actor _ record bound).2.2.2.2.1
  have same := congrArg (fun g : Grant => g.connection.target.version) (Option.some.inj auth.2.2)
  exact h same

def impactStep (reached : List Address) (link : Connection) : List Address :=
  if reached.contains link.target && !reached.contains link.consumer then reached ++ [link.consumer] else reached

def retentionStep (reached : List Address) (link : Connection) : List Address :=
  if link.effect = .retaining ∧ reached.contains link.consumer = true ∧ reached.contains link.target = false
  then reached ++ [link.target] else reached

def impact (connections : List Connection) (changed : Address) : List Address :=
  let reached := connections.foldl (fun known _ => connections.foldl impactStep known) [changed]
  reached.filter (· != changed)

def retained (connections : List Connection) (roots : List Address) : List Address :=
  connections.foldl (fun known _ => connections.foldl retentionStep known) roots

theorem observing_step_preserves_retention (reached : List Address) (link : Connection)
    (h : link.effect = .observing) : retentionStep reached link = reached := by
  simp [retentionStep, h]

def repairRoom : Address := ⟨"repair-cafe", "room", "33"⟩
def repairAsset : Address := ⟨"sim-warehouse", "repair-cafe.espresso", "approved-glb"⟩
def repairSocket : Socket :=
  ⟨repairRoom, "MACHINE-001", "room-owner", ⟨"AddressableAssetSocket/1", "room.furnishing", "asset"⟩, .retaining⟩
def repairPlug : Plug := ⟨repairAsset, repairSocket.signature⟩
def repairGrant : Grant := ⟨true, "room-owner", "installer", connection repairSocket repairPlug⟩

theorem repair_cafe_exact_binding :
    bind repairSocket repairPlug repairRoom "installer" (some repairGrant) = .bound (connection repairSocket repairPlug) := by decide

def serializer : Address := ⟨"rendering", "html.serialize", "module-v1"⟩
def contract : Address := ⟨"rendering", "html-serialize", "contract-v1"⟩
def harbor : Address := ⟨"work-boards", "Harborboard", "build-1"⟩
def garden : Address := ⟨"work-boards", "WorkGarden browser", "build-1"⟩
def linux : Address := ⟨"work-boards", "WorkGarden Linux surface", "build-1"⟩

def workLinks : List Connection :=
  let signature := Interface.mk "RenderDependency/1" "render.requires"
  [⟨harbor, contract, "serializer-contract", signature "contract", .retaining⟩,
   ⟨harbor, serializer, "direct-module", signature "module", .retaining⟩,
   ⟨garden, contract, "browser-review", signature "contract", .observing⟩,
   ⟨contract, serializer, "implementation", signature "module", .retaining⟩]

def indirect : List Connection := workLinks.filter (fun link => link.slot != "direct-module")
def disconnected : List Connection := indirect.filter (fun link => link.slot != "serializer-contract")

theorem work_boards_two_paths :
    impact workLinks serializer = [harbor, contract, garden] ∧
    impact indirect serializer = [contract, harbor, garden] ∧
    impact disconnected serializer = [contract, garden] := by decide

theorem work_boards_observation_and_retention :
    (impact workLinks serializer).contains linux = false ∧
    retained workLinks [harbor] = [harbor, contract, serializer] ∧
    retained workLinks [garden] = [garden] := by decide

end Addressability
