import BindingLifecycle

open BindingLifecycle

def verdictText : Verdict → String
  | .committed => "committed"
  | .replayed => "replayed"
  | .saveFailed => "save-failed"
  | .operationConflict => "operation-conflict"
  | .stale => "stale"
  | .unauthorized => "unauthorized"
  | .unknownVersion => "unknown-version"
  | .bindingRefused => "binding-refused"
  | .takeRefused => "take-refused"
  | .coverageUnknown => "coverage-unknown"
  | .inUse => "in-use"

def main : IO Unit := do
  for coverage in [true, false] do
    for row in cafe coverage do
      let snap := row.state.snapshot
      IO.println (String.intercalate "," [toString coverage, verdictText row.verdict, toString row.state.revision,
        (snap.binding.map (·.target.version)).getD "-",
        (snap.take.map (fun take => s!"{take.target.version}:{take.active}")).getD "-",
        String.intercalate "/" (snap.available.map (·.version)),
        (row.receipt.map (fun r => s!"{r.command.id}:{r.revision}")).getD "-",
        String.intercalate "/" (row.state.receipts.map (·.command.id))])
