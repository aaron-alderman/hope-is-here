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

end Sharing
