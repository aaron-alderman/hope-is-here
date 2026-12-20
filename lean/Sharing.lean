namespace Sharing

inductive AudienceKind
  | privateAlbum | named | anyoneWithLink
  deriving DecidableEq

structure Audience where
  kind : AudienceKind
  people : List String
  deriving DecidableEq

structure Permission where
  id : String
  album : String
  revision : String
  approved : Bool
  audience : Audience

structure Proposal where
  album : String
  revision : String
  choice : Option Audience
  permission : Option Permission

inductive Decision
  | refuse | keepPrivate | share (audience : Audience)
  deriving DecidableEq

/-- The whitespace removed by Encounter's JavaScript `text.trim` port. -/
private def trimmedWhitespace (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || (8192 ≤ n && n ≤ 8202) ||
    [32, 160, 5760, 8232, 8233, 8239, 8287, 12288, 65279].contains n

def named (s : String) : Bool :=
  s.toList.any (fun c => !trimmedWhitespace c)

def validAudience (a : Audience) : Bool :=
  match a.kind with
  | .named => !a.people.isEmpty && a.people.all named &&
      a.people.eraseDups.length == a.people.length
  | .privateAlbum | .anyoneWithLink => a.people.isEmpty

def sameAudience (a b : Audience) : Bool :=
  a.kind == b.kind && a.people.all b.people.contains && b.people.all a.people.contains

def authorizes (r : Proposal) (a : Audience) (p : Permission) : Bool :=
  named p.id && p.approved && p.album == r.album && p.revision == r.revision &&
    validAudience p.audience && sameAudience a p.audience

/-- Assess a proposed share of a currently unpublished album. -/
def assess (r : Proposal) : Decision :=
  match r.choice with
  | none => .refuse
  | some a =>
    if !named r.album || !named r.revision || !validAudience a then .refuse
    else if a.kind == .privateAlbum then .keepPrivate
    else
      match r.permission with
      | none => .refuse
      | some p => if authorizes r a p then .share a else .refuse

theorem missing_choice_refuses (r : Proposal) (h : r.choice = none) : assess r = .refuse := by
  simp [assess, h]

theorem missing_permission_cannot_share (r : Proposal) (a : Audience)
    (h : r.permission = none) : assess r ≠ .share a := by
  cases hc : r.choice with
  | none => simp [assess, hc]
  | some choice =>
    simp only [assess, hc, h]
    split
    · intro bad; cases bad
    · split <;> (intro bad; cases bad)

theorem share_requires_exact_choice_and_permission (r : Proposal) (a : Audience)
    (h : assess r = .share a) :
    r.choice = some a ∧ ∃ p : Permission, r.permission = some p ∧ authorizes r a p = true := by
  cases hc : r.choice with
  | none => simp [assess, hc] at h
  | some choice =>
    simp only [assess, hc] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases hp : r.permission with
        | none => simp [hp] at h
        | some p =>
          simp only [hp] at h
          split at h
          · next authorized =>
              cases h
              exact ⟨rfl, ⟨p, rfl, authorized⟩⟩
          · cases h

theorem changed_audience_needs_new_permission (r : Proposal) (a : Audience) (p : Permission)
    (h : r.permission = some p) (different : sameAudience a p.audience = false) :
    assess r ≠ .share a := by
  intro shared
  obtain ⟨_, review, reviewed, authorized⟩ := share_requires_exact_choice_and_permission r a shared
  have same : p = review := Option.some.inj (h.symm.trans reviewed)
  rw [← same] at authorized
  simp [authorizes, different] at authorized

theorem stale_permission_cannot_share (r : Proposal) (a : Audience) (p : Permission)
    (h : r.permission = some p) (stale : p.revision ≠ r.revision) :
    assess r ≠ .share a := by
  intro shared
  obtain ⟨_, review, reviewed, authorized⟩ := share_requires_exact_choice_and_permission r a shared
  have same : p = review := Option.some.inj (h.symm.trans reviewed)
  rw [← same] at authorized
  simp [authorizes, stale] at authorized

theorem private_choice_cannot_share (r : Proposal) (a : Audience)
    (h : r.choice = some ⟨.privateAlbum, []⟩) : assess r ≠ .share a := by
  simp only [assess, h]
  split
  · intro bad; cases bad
  · simp

def twoFriends : Audience := ⟨.named, ["Lee", "Sam"]⟩
def linkAudience : Audience := ⟨.anyoneWithLink, []⟩
def privateAudience : Audience := ⟨.privateAlbum, []⟩
def examplePermission (audience : Audience) : Permission :=
  ⟨"approval-1", "family-album", "draft-1", true, audience⟩
def exampleProposal (choice : Option Audience) (permission : Option Permission) : Proposal :=
  ⟨"family-album", "draft-1", choice, permission⟩

theorem photo_album_examples :
    assess (exampleProposal none (some (examplePermission linkAudience))) = .refuse ∧
    assess (exampleProposal (some twoFriends) none) = .refuse ∧
    assess (exampleProposal (some twoFriends) (some (examplePermission twoFriends))) = .share twoFriends ∧
    assess (exampleProposal (some ⟨.named, ["Lee", "Jo"]⟩) (some (examplePermission twoFriends))) = .refuse ∧
    assess (exampleProposal (some linkAudience) (some (examplePermission twoFriends))) = .refuse ∧
    assess (exampleProposal (some linkAudience) (some (examplePermission linkAudience))) = .share linkAudience ∧
    assess (exampleProposal (some privateAudience) (some (examplePermission linkAudience))) = .keepPrivate ∧
    assess (exampleProposal (some twoFriends)
      (some { examplePermission twoFriends with revision := "old-draft" })) = .refuse := by decide

inductive AccessAction
  | view | download
  deriving DecidableEq

structure AccessGrant where
  permission : Permission
  startsAt : Nat
  expiresAt : Nat
  actions : List AccessAction
  purpose : String

structure AccessRequest where
  album : String
  revision : String
  choice : Option Audience
  grant : Option AccessGrant
  selectedPermission : String
  viewer : String
  hasLink : Bool
  action : AccessAction
  purpose : String
  now : Option Nat
  readCurrent : Bool
  revokedPermissions : Option (List String)
  savedCopy : Bool

structure AccessDecision where
  permitted : Bool
  savedCopyOutsideService : Bool
  deriving DecidableEq

def audienceAllows (r : AccessRequest) (g : AccessGrant) : Bool :=
  match assess ⟨r.album, r.revision, r.choice, some g.permission⟩ with
  | .share a =>
    match a.kind with
    | .named => named r.viewer && a.people.contains r.viewer
    | .anyoneWithLink => r.hasLink
    | .privateAlbum => false
  | _ => false

def validTick (n : Nat) : Bool := n ≤ 9007199254740991

def permitsAccess (r : AccessRequest) : Bool :=
  match r.grant, r.now, r.revokedPermissions with
  | some g, some now, some revoked =>
    r.readCurrent && revoked.all named && !(revoked.contains g.permission.id) &&
    r.selectedPermission == g.permission.id && named g.purpose && g.purpose == r.purpose &&
    g.actions.contains r.action && audienceAllows r g &&
    validTick now && validTick g.startsAt && validTick g.expiresAt &&
    g.startsAt ≤ now && now < g.expiresAt
  | _, _, _ => false

def checkAccess (r : AccessRequest) : AccessDecision := ⟨permitsAccess r, r.savedCopy⟩

def revokePermission (revoked : List String) (id : String) : List String :=
  if id ∈ revoked then revoked else revoked ++ [id]

theorem revoked_id_is_retained (revoked : List String) (id : String) :
    id ∈ revokePermission revoked id := by
  by_cases h : id ∈ revoked <;> simp [revokePermission, h]

theorem revoke_idempotent (revoked : List String) (id : String) :
    revokePermission (revokePermission revoked id) id = revokePermission revoked id := by
  change (if id ∈ revokePermission revoked id then revokePermission revoked id else
    revokePermission revoked id ++ [id]) = revokePermission revoked id
  simp [revoked_id_is_retained]

theorem access_before_start_refused (r : AccessRequest) (g : AccessGrant) (now : Nat)
    (hg : r.grant = some g) (ht : r.now = some now) (early : now < g.startsAt) :
    (checkAccess r).permitted = false := by
  cases h : r.revokedPermissions <;> simp [checkAccess, permitsAccess, hg, ht, h, Nat.not_le.mpr early]

theorem access_at_or_after_expiry_refused (r : AccessRequest) (g : AccessGrant) (now : Nat)
    (hg : r.grant = some g) (ht : r.now = some now) (expired : g.expiresAt ≤ now) :
    (checkAccess r).permitted = false := by
  cases h : r.revokedPermissions <;> simp [checkAccess, permitsAccess, hg, ht, h, Nat.not_lt.mpr expired]

theorem revoked_permission_refuses_access (r : AccessRequest) (g : AccessGrant) (revoked : List String)
    (hg : r.grant = some g) :
    (checkAccess { r with revokedPermissions := some (revokePermission revoked g.permission.id) }).permitted = false := by
  cases h : r.now <;> simp [checkAccess, permitsAccess, hg, h, revoked_id_is_retained]

theorem action_needs_its_own_permission (r : AccessRequest) (g : AccessGrant)
    (hg : r.grant = some g) (missing : g.actions.contains r.action = false) :
    (checkAccess r).permitted = false := by
  have notGranted : r.action ∉ g.actions := by simpa using missing
  cases ht : r.now <;> cases hr : r.revokedPermissions <;>
    simp [checkAccess, permitsAccess, hg, ht, hr, notGranted]

theorem missing_current_revocations_refuses (r : AccessRequest) (h : r.revokedPermissions = none) :
    (checkAccess r).permitted = false := by
  cases hg : r.grant <;> cases ht : r.now <;> simp [checkAccess, permitsAccess, h, hg, ht]

theorem missing_grant_refuses_access (r : AccessRequest) (h : r.grant = none) :
    (checkAccess r).permitted = false := by simp [checkAccess, permitsAccess, h]

theorem stale_state_refuses_access (r : AccessRequest) (h : r.readCurrent = false) :
    (checkAccess r).permitted = false := by
  cases hg : r.grant <;> cases ht : r.now <;> cases hr : r.revokedPermissions <;>
    simp [checkAccess, permitsAccess, h, hg, ht, hr]

theorem prior_permission_refuses_access (r : AccessRequest) (g : AccessGrant)
    (hg : r.grant = some g) (old : r.selectedPermission ≠ g.permission.id) :
    (checkAccess r).permitted = false := by
  cases ht : r.now <;> cases hr : r.revokedPermissions <;> simp [checkAccess, permitsAccess, hg, ht, hr, old]

/-- A service refusal cannot change the report of a copy already held elsewhere. -/
theorem saved_copy_unchanged (r : AccessRequest) : (checkAccess r).savedCopyOutsideService = r.savedCopy := rfl

end Sharing
