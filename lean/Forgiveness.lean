/-!
# Forgiveness: releasing a claim without erasing the record

M12 (norm). Forgiveness is not forgetting (the record stays), not restored trust (trust is still
evidence), not excusing (the breach is still a breach), and not reconciliation (that needs both).
It releases the claim and reopens the future.
-/

namespace Forgiveness

structure Rel where
  record : List String   -- every breach, kept
  claims : Nat           -- unreleased claims held by the one wronged
  trust : Nat            -- evidence about the other, in whole units
  committed : Bool
  reconciled : Bool

/-- A breach is recorded, adds a claim, and costs trust. -/
def breach (what : String) (cost : Nat) (r : Rel) : Rel :=
  { r with record := r.record ++ [what], claims := r.claims + 1, trust := r.trust - cost,
           reconciled := false }

/-- Forgiveness: the one wronged releases every claim and renews commitment. Nothing else moves. -/
def forgive (r : Rel) : Rel :=
  { r with claims := 0, committed := true }

/-- Reconciliation needs both: the claim released and the other party's repentance. -/
def reconcile (repented : Bool) (r : Rel) : Rel :=
  if repented && r.claims == 0 then { r with reconciled := true } else r

theorem forgive_keeps_record (r : Rel) : (forgive r).record = r.record := rfl

theorem forgive_keeps_trust (r : Rel) : (forgive r).trust = r.trust := rfl

theorem forgive_releases (r : Rel) : (forgive r).claims = 0 := rfl

theorem forgive_renews_commitment (r : Rel) : (forgive r).committed = true := rfl

/-- Forgiving twice is forgiving once: it can always be given again. -/
theorem forgive_idem (r : Rel) : forgive (forgive r) = forgive r := rfl

/-- Without the other's repentance, nothing is reconciled, whatever has been forgiven. -/
theorem no_reconciliation_without_repentance (r : Rel) :
    reconcile false r = r := by
  rfl

/-- Repentance without forgiveness does not reconcile either. -/
theorem no_reconciliation_while_claims_held (r : Rel) (h : r.claims ≠ 0) :
    reconcile true r = r := by
  cases r with
  | mk record claims trust committed reconciled =>
    cases claims
    · exact False.elim (h rfl)
    · rfl

theorem forgiven_and_repented_reconciles (r : Rel) :
    (reconcile true (forgive r)).reconciled = true := by
  rfl

/-! ## Over a life: seventy times seven -/

/-- Each round: a breach, then forgiveness. -/
def rounds (cost : Nat) : List String → Rel → Rel
  | [], r => r
  | w :: ws, r => rounds cost ws (forgive (breach w cost r))

/-- Each round: a breach, never forgiven. -/
def unforgiven (cost : Nat) : List String → Rel → Rel
  | [], r => r
  | w :: ws, r => unforgiven cost ws (breach w cost r)

/-- However many breaches, forgiveness leaves no claim standing... -/
theorem rounds_release_all (cost : Nat) (ws : List String) (r : Rel) (hr : r.claims = 0) :
    (rounds cost ws r).claims = 0 := by
  induction ws generalizing r with
  | nil => exact hr
  | cons w ws ih => exact ih _ rfl

private theorem appendNil (xs : List α) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

private theorem appendAssoc (xs ys zs : List α) : (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

/-- ...and erases nothing: every breach is still on the record. -/
theorem rounds_keep_every_record (cost : Nat) (ws : List String) (r : Rel) :
    (rounds cost ws r).record = r.record ++ ws := by
  induction ws generalizing r with
  | nil => exact (appendNil _).symm
  | cons w ws ih =>
    change (rounds cost ws (forgive (breach w cost r))).record = _
    rw [ih]
    change (r.record ++ [w]) ++ ws = r.record ++ (w :: ws)
    exact appendAssoc _ _ _

/-- Without forgiveness, claims accumulate one for one: bitterness is a count. -/
theorem unforgiven_accumulates (cost : Nat) (ws : List String) (r : Rel) :
    (unforgiven cost ws r).claims = r.claims + ws.length := by
  induction ws generalizing r with
  | nil => rfl
  | cons w ws ih =>
    change (unforgiven cost ws (breach w cost r)).claims = _
    rw [ih]
    change (r.claims + 1) + ws.length = r.claims + (ws.length + 1)
    rw [Nat.add_assoc, Nat.add_comm 1]

/-- What `n` breaches at `cost` do to trust `t`, step by step (truncated at zero). -/
def drain (cost : Nat) : Nat → Nat → Nat
  | 0, t => t
  | n + 1, t => drain cost n (t - cost)

theorem rounds_trust (cost : Nat) (ws : List String) (r : Rel) :
    (rounds cost ws r).trust = drain cost ws.length r.trust := by
  induction ws generalizing r with
  | nil => rfl
  | cons w ws ih => simp only [rounds, List.length_cons, drain]; rw [ih]; rfl

theorem unforgiven_trust (cost : Nat) (ws : List String) (r : Rel) :
    (unforgiven cost ws r).trust = drain cost ws.length r.trust := by
  induction ws generalizing r with
  | nil => rfl
  | cons w ws ih => simp only [unforgiven, List.length_cons, drain]; rw [ih]; rfl

/-- Trust is evidence either way: forgiving does not change what the breaches cost it. -/
theorem forgiveness_does_not_buy_trust (cost : Nat) (ws : List String) (r : Rel) :
    (rounds cost ws r).trust = (unforgiven cost ws r).trust := by
  rw [rounds_trust, unforgiven_trust]

end Forgiveness
