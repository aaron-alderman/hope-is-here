import Care

open Care

def main : IO Unit := do
  for (capacityName, capacity) in [("unable", Capacity.unable), ("learning", .learning), ("ready", .ready)] do
    for (burdenName, burden) in [("ordinary", Burden.ordinary), ("unfair-transfer", .unfairTransfer), ("unnecessary", .unnecessary)] do
      for (responseName, response) in [
        ("parent-carries", Response.parentCarries), ("carry-together", .carryTogether),
        ("supported-attempt", .supportedAttempt), ("child-carries", .childCarries),
        ("intervene", .intervene), ("remove", .remove)] do
        for needs in [false, true] do
          for refusal in [false, true] do
            for role in [false, true] do
              for service in [false, true] do
                for agency in [false, true] do
                  let checks : Safeguards := ⟨needs, refusal, role, service, agency⟩
                  let verdict := permits checks capacity burden response
                  IO.println s!"{capacityName},{burdenName},{responseName},{needs},{refusal},{role},{service},{agency},{verdict}"
