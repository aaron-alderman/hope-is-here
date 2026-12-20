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
