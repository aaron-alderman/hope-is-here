/-!
# Covenant

Binding oneself over time. The mechanics are norms; Lean checks what follows from them.
The reading of each biblical covenant as unconditional, conditional or disciplined is a
textual assumption with rival readings, and enters here only as data.
-/

namespace Covenant

inductive Terms
  | unconditional
  | disciplined
  | conditional
  deriving DecidableEq

inductive Status
  | inForce
  | inForceDisciplined
  | breached
  deriving DecidableEq

def onBreach : Terms → Status
  | .unconditional => .inForce
  | .disciplined => .inForceDisciplined
  | .conditional => .breached

/-- Status after a run of breaches. -/
def afterBreaches (t : Terms) : List Unit → Status
  | [] => .inForce
  | _ :: bs => match afterBreaches t bs with
    | .breached => .breached
    | _ => onBreach t

/-- An unconditional covenant stands through any number of breaches. -/
theorem unconditional_stands (bs : List Unit) :
    afterBreaches .unconditional bs = .inForce := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (match afterBreaches .unconditional bs with | Status.breached => Status.breached | _ => onBreach .unconditional) = Status.inForce
    rw [ih]
    rfl

/-- A disciplined covenant is never dissolved, only corrected (the Davidic shape). -/
theorem disciplined_never_dissolves (bs : List Unit) :
    afterBreaches .disciplined bs ≠ .breached := by
  induction bs with
  | nil => intro h; exact Status.noConfusion h
  | cons b bs ih =>
    change (match afterBreaches .disciplined bs with | Status.breached => Status.breached | _ => onBreach .disciplined) ≠ Status.breached
    cases h : afterBreaches .disciplined bs
    · intro q; exact Status.noConfusion q
    · intro q; exact Status.noConfusion q
    · exact False.elim (ih h)

/-! ## Self-binding -/

/-- One may remove options only from oneself, freely and openly. -/
def mayBind (binder bound : String) (consent disclosed : Bool) : Bool :=
  binder == bound && consent && disclosed

theorem cannot_bind_another (binder bound : String) (c d : Bool) (h : binder ≠ bound) :
    mayBind binder bound c d = false := by
  have different : (binder == bound) = false := by
    cases hh : (binder == bound)
    · rfl
    · exact False.elim (h (eq_of_beq hh))
  unfold mayBind
  rw [different]
  rfl

/-! ## Marriage, as covenant -/

structure Outcome where
  reconcileOpen : Bool
  released : Bool

def marriageBreach (exceptions : List String) (breach : String) (chooseRelease : Bool) : Outcome :=
  { reconcileOpen := true, released := exceptions.contains breach && chooseRelease }

theorem reconciliation_always_open (ex : List String) (b : String) (c : Bool) :
    (marriageBreach ex b c).reconcileOpen = true := rfl

/-- Release requires both a named exception and a choice. -/
theorem release_needs_exception_and_choice (ex : List String) (b : String) (c : Bool)
    (h : (marriageBreach ex b c).released = true) :
    ex.contains b = true ∧ c = true := by
  change (ex.contains b && c) = true at h
  cases he : ex.contains b
  · rw [he] at h
    exact Bool.noConfusion h
  · rw [he] at h
    exact ⟨rfl, h⟩

/-- The exception permits release; it never requires it. -/
theorem exception_never_forces (ex : List String) (b : String) :
    (marriageBreach ex b false).released = false := by
  unfold marriageBreach
  cases ex.contains b <;> rfl

/-! ## Commitment and trust are different variables -/

inductive Form
  | covenant
  | contract
  deriving DecidableEq

/-- Commitment held after trust has moved to `t`, with a contract dissolving below `floor`. -/
def held (f : Form) (commitment t floor : Nat) : Nat :=
  match f with
  | .covenant => commitment
  | .contract => if floor ≤ t then commitment else 0

/-- Under covenant, commitment does not depend on trust at all. -/
theorem covenant_commitment_independent (c t₁ t₂ floor : Nat) :
    held .covenant c t₁ floor = held .covenant c t₂ floor := rfl

/-- Under contract, trust below the floor ends the commitment. -/
theorem contract_ends_below_floor (c t floor : Nat) (h : t < floor) :
    held .contract c t floor = 0 := by
  change (if floor ≤ t then c else 0) = 0
  exact if_neg (Nat.not_le_of_lt h)

end Covenant
