import Sharing

open Sharing

def main : IO Unit := do
  let audiences : List (String × Option Audience) := [
    ("missing", none), ("private", some privateAudience), ("two-friends", some twoFriends),
    ("reordered", some ⟨.named, ["Sam", "Lee"]⟩),
    ("different-friends", some ⟨.named, ["Lee", "Jo"]⟩),
    ("duplicate", some ⟨.named, ["Lee", "Lee"]⟩),
    ("blank-name", some ⟨.named, ["Lee", String.singleton (Char.ofNat 160)]⟩),
    ("anyone-with-link", some linkAudience)]
  for (choiceName, choice) in audiences do
    for (permissionName, permittedAudience) in audiences do
      for record in ["current", "stale", "other-album", "declined"] do
        let permission := permittedAudience.map fun audience =>
          { examplePermission audience with
            revision := if record == "stale" then "old-draft" else "draft-1"
            album := if record == "other-album" then "other-album" else "family-album"
            approved := record != "declined" }
        let result := match assess (exampleProposal choice permission) with
          | .refuse => "refuse"
          | .keepPrivate => "keep-private"
          | .share audience =>
            let kind := match audience.kind with
              | .privateAlbum => "private"
              | .named => "named"
              | .anyoneWithLink => "anyone-with-link"
            s!"share:{kind}:{String.intercalate "/" audience.people}"
        IO.println s!"{choiceName},{permissionName},{record},{result}"

  for state in ["before", "start", "active", "expiry", "expired", "revoked", "missing-status",
      "stale-state", "missing-grant", "replaced-grant", "changed-album", "private-now", "wrong-purpose", "missing-clock"] do
    for (audienceName, audience, viewer, hasLink) in [
        ("two-friends", twoFriends, "Lee", false), ("two-friends", twoFriends, "Jo", true),
        ("anyone-with-link", linkAudience, "", true), ("anyone-with-link", linkAudience, "", false)] do
      for (actionGroup, actions) in [("view-only", [AccessAction.view]), ("view-download", [.view, .download])] do
        for (actionName, action) in [("view", AccessAction.view), ("download", .download)] do
          for savedCopy in [false, true] do
            let grant : AccessGrant := ⟨examplePermission audience, 10, 20, actions, "family-sharing"⟩
            let time := if state == "before" then 9 else if state == "start" then 10
              else if state == "expiry" then 20 else if state == "expired" then 21 else 12
            let request : AccessRequest := {
              album := "family-album"
              revision := if state == "changed-album" then "draft-2" else "draft-1"
              choice := some (if state == "private-now" then privateAudience else audience)
              grant := if state == "missing-grant" then none else some grant
              selectedPermission := if state == "replaced-grant" then "approval-2" else "approval-1"
              viewer := viewer
              hasLink := hasLink
              action := action
              purpose := if state == "wrong-purpose" then "other-use" else "family-sharing"
              now := if state == "missing-clock" then none else some time
              readCurrent := state != "stale-state"
              revokedPermissions := if state == "missing-status" then none
                else some (if state == "revoked" then revokePermission [] "approval-1" else [])
              savedCopy := savedCopy
            }
            let result := checkAccess request
            let verdict := if result.permitted then "permit" else "refuse"
            let copy := if result.savedCopyOutsideService then "outside-service" else "none-reported"
            IO.println s!"access,{state},{audienceName},{viewer},{if hasLink then "yes" else "no"},{actionGroup},{actionName},{if savedCopy then "yes" else "no"},{verdict},{copy}"
