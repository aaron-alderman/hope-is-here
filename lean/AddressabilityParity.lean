import Addressability

open Addressability

def describe : Decision → String
  | .inexact => "inexact-address"
  | .incompatible => "incompatible"
  | .stale => "stale"
  | .unauthorized => "unauthorized"
  | .bound c => String.intercalate "," ["bound", c.target.scope, c.target.handle, c.target.version,
      if c.effect = .retaining then "retaining" else "observing"]

def main : IO Unit := do
  let standard := bind repairSocket
  let grant := some repairGrant
  let approved := standard repairPlug repairRoom "installer"
  let offer := fun plug => standard plug repairRoom "installer" grant
  let variants := [
    ("exact", approved grant),
    ("bare-path", offer { repairPlug with target := ⟨"", "", ""⟩ }),
    ("alias", offer { repairPlug with target := { repairAsset with version := "latest" } }),
    ("wrong-contract", offer { repairPlug with signature := { repairPlug.signature with contract := "AddressableAssetSocket/2" } }),
    ("wrong-role", offer { repairPlug with signature := { repairPlug.signature with role := "room.preview" } }),
    ("wrong-kind", offer { repairPlug with signature := { repairPlug.signature with kind := "report" } }),
    ("replacement", offer { repairPlug with target := { repairAsset with version := "replacement-glb" } }),
    ("wrong-owner", approved (some { repairGrant with issuer := "other-owner" })),
    ("wrong-actor", standard repairPlug repairRoom "other-installer" grant),
    ("no-grant", approved none),
    ("stale", standard repairPlug { repairRoom with version := "34" } "installer" grant)]
  for (variant, decision) in variants do
    IO.println s!"{variant},{describe decision}"
  let work := [
    ("impact", impact workLinks serializer),
    ("withoutDirect", impact indirect serializer),
    ("withoutHarborboard", impact disconnected serializer),
    ("retainedByHarborboard", retained workLinks [harbor]),
    ("retainedByBrowser", retained workLinks [garden])]
  for (key, addresses) in work do
    IO.println (String.intercalate "," (key :: addresses.map (·.handle)))
