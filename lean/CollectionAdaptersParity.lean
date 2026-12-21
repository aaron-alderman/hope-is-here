import CollectionAdapters

open Addressability CollectionAdapters

def fitText : Fit → String
  | .adapted => "adapted" | .invalidRequest => "invalid-request" | .invalidMembership => "invalid-membership"
  | .contractHasNoOrder => "contract-has-no-order" | .orderUnverified => "order-unverified"

def changeText : Change → String
  | .invalidContract => "invalid-contract" | .unchanged => "unchanged" | .newVersionRequired => "new-version-required"
  | .breakingChange => "breaking-change" | .equivalentVersion => "equivalent-version" | .compatibleExtension => "compatible-extension"

def adoptionText : Adoption → String
  | .invalidContract => "invalid-contract" | .newVersionRequired => "new-version-required" | .pinned => "pinned"
  | .approvalRequired => "approval-required" | .fitRefused => "fit-refused" | .migrationRequired => "migration-required"
  | .adopted => "adopted"

def coordinate (a : Address) : String := s!"{a.scope}/{a.handle}@{a.version}"

def printFit (name : String) (projection : Projection) : IO Unit := do
  let members := projection.members.map fun entry =>
    String.intercalate "|" [coordinate entry.member, (entry.ordinal.map toString).getD "-",
      entry.source.predicate, coordinate entry.source.start, coordinate entry.source.finish,
      coordinate entry.source.origin, (entry.source.ordinal.map toString).getD "-"]
  IO.println (String.intercalate "\t" [name, fitText projection.verdict, String.intercalate ";" members])

def main : IO Unit := do
  for shape in [Shape.claimipedia, .worldwright, .harborboard, .simMuseum] do
    printFit (shapeName shape ++ "-inventory") (fit shape "1" .inventory)
    printFit (shapeName shape ++ "-ordered") (fit shape "2" .ordered)
  for variant in ["missing-order", "duplicate-order", "invalid-order"] do
    printFit variant (fit .simMuseum "2" .ordered variant)
  printFit "old-ordered" (fit .simMuseum "1" .ordered)
  printFit "old-empty" (fit .simMuseum "1" .inventory "empty")
  printFit "new-empty" (fit .simMuseum "3" .inventory "empty")
  printFit "wrong-direction" (fit .claimipedia "1" .inventory "wrong-direction")
  printFit "duplicate-member" (fit .worldwright "1" .inventory "duplicate-member")
  let prior := contract "1"
  let extended := contract "2"
  let broken := contract "3"
  IO.println s!"changedInPlace\t{changeText (evolve prior { prior with ordered := true })}"
  IO.println s!"extension\t{changeText (evolve prior extended)}"
  IO.println s!"breaking\t{changeText (evolve extended broken)}"
  let adoptions := [sampleAdoption .simMuseum "1" .inventory "none",
    sampleAdoption .simMuseum "2" .ordered "none", sampleAdoption .simMuseum "2" .ordered "grant",
    sampleAdoption .claimipedia "2" .ordered "grant", sampleAdoption .simMuseum "3" .inventory "grant",
    sampleAdoption .simMuseum "3" .inventory "wrong-migration", sampleAdoption .simMuseum "3" .inventory "migration"]
  for (verdict, pinned) in adoptions do
    IO.println s!"adoption\t{adoptionText verdict}\t{pinned.version}"
