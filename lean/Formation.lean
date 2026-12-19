/-!
# Formation: the core, in Lean

Honest junctures, by kind:
* identity   — a theorem below, checked by Lean; `#print axioms` in `Audit.lean` shows what it rests on.
* hypothesis — never an `axiom`. It enters as a named premise, so every theorem that uses it says so.
* assumption — a definition chosen on purpose (a parameter, a model shape). Changing it changes the model.
* norm       — a rule we adopt (a guard, a constitution). Lean checks its consequences, not its rightness.

The kenotic result is `fixedPoint_without_faithfulness`: the system can reach self-agreement while wrong,
so it cannot certify itself. Only an outside witness (`diverse_build_detects`) can.
-/

namespace Formation

/-! ## Guards: three verdicts (norm) -/

inductive CheckKind
  | blocking
  | residual
  deriving DecidableEq

structure Check where
  ok : Bool
  kind : CheckKind

inductive Verdict
  | admit
  | admitWithResidual
  | refuse
  deriving DecidableEq

def failed (k : CheckKind) (cs : List Check) : Bool :=
  cs.any fun c => !c.ok && decide (c.kind = k)

def guard (cs : List Check) : Verdict :=
  if failed .blocking cs then .refuse
  else if failed .residual cs then .admitWithResidual
  else .admit

private theorem anyWitness (p : α → Bool) (xs : List α) :
    xs.any p = true ↔ ∃ x ∈ xs, p x = true := by
  induction xs with
  | nil =>
    exact ⟨fun h => Bool.noConfusion h, fun ⟨x, hx, _⟩ => nomatch hx⟩
  | cons a as ih =>
    change (p a || as.any p) = true ↔ _
    constructor
    · intro h
      cases ha : p a
      · rw [ha] at h
        obtain ⟨x, hx, ok⟩ := ih.mp h
        exact ⟨x, List.Mem.tail a hx, ok⟩
      · exact ⟨a, List.Mem.head as, ha⟩
    · rintro ⟨x, hx, ok⟩
      cases hx with
      | head => rw [ok]; rfl
      | tail b mem =>
        rw [ih.mpr ⟨x, mem, ok⟩]
        exact Bool.or_true _

private theorem boolAnd (a b : Bool) (h : (a && b) = true) : a = true ∧ b = true := by
  cases a
  · exact Bool.noConfusion h
  · exact ⟨rfl, h⟩

theorem failed_iff (k : CheckKind) (cs : List Check) :
    failed k cs = true ↔ ∃ c ∈ cs, c.ok = false ∧ c.kind = k := by
  unfold failed
  constructor
  · intro h
    obtain ⟨c, mem, verdict⟩ := (anyWitness _ _).mp h
    have both := boolAnd _ _ verdict
    have failed : c.ok = false := by
      cases hc : c.ok
      · rfl
      · have wrong := both.1
        rw [hc] at wrong
        exact Bool.noConfusion wrong
    exact ⟨c, mem, failed, of_decide_eq_true both.2⟩
  · rintro ⟨c, mem, bad, kind⟩
    apply (anyWitness _ _).mpr
    refine ⟨c, mem, ?_⟩
    rw [bad, kind]
    exact decide_eq_true rfl

/-- Refusal happens exactly when some blocking check fails. -/
theorem guard_refuse_iff (cs : List Check) :
    guard cs = .refuse ↔ ∃ c ∈ cs, c.ok = false ∧ c.kind = .blocking := by
  have b : guard cs = .refuse ↔ failed .blocking cs = true := by
    unfold guard
    cases hb : failed .blocking cs <;> cases hr : failed .residual cs
    · exact ⟨fun h => Verdict.noConfusion h, fun h => Bool.noConfusion h⟩
    · exact ⟨fun h => Verdict.noConfusion h, fun h => Bool.noConfusion h⟩
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
  exact b.trans (failed_iff _ _)

/-- A clean admit means every check passed. -/
theorem guard_admit_all_ok (cs : List Check) (h : guard cs = .admit) :
    ∀ c ∈ cs, c.ok = true := by
  intro c hc
  cases hok : c.ok
  · have impossible (k : CheckKind) (hk : c.kind = k) : False := by
      have bad := (failed_iff k cs).mpr ⟨c, hc, hok, hk⟩
      unfold guard at h
      cases k
      · rw [bad] at h
        exact Verdict.noConfusion h
      · cases hb : failed .blocking cs
        · rw [hb, bad] at h
          exact Verdict.noConfusion h
        · rw [hb] at h
          exact Verdict.noConfusion h
    exact False.elim (impossible _ rfl)
  · rfl

/-! ## Promotion: one rung at a time (norm) -/

def promote (fromRung toRung : Nat) (v : Verdict) (needJudge judged : Bool) : Nat :=
  if toRung = fromRung + 1 ∧ v ≠ .refuse ∧ (needJudge = true → judged = true) then toRung
  else fromRung

/-- A promotion either does nothing or moves exactly one rung. -/
theorem promote_one_step (f t : Nat) (v : Verdict) (n j : Bool) :
    promote f t v n j = f ∨ promote f t v n j = f + 1 := by
  unfold promote
  split
  · next h => exact Or.inr h.1
  · exact Or.inl rfl

/-- Without judgement, a promotion that needs it never moves. -/
theorem promote_needs_judge (f t : Nat) (v : Verdict) :
    promote f t v true false = f := by
  unfold promote
  split
  · next h => exact False.elim (Bool.noConfusion (h.2.2 rfl))
  · rfl

/-! ## Replication cannot create budget (norm: a child's budget comes out of its parent's) -/

structure Lineage where
  pop : Nat
  budget : Nat
  spent : Nat

/-- One generation: every member spawns two children at `unit` each, if the budget allows. -/
def spawn (unit : Nat) (s : Lineage) : Lineage :=
  if s.pop * 2 * unit ≤ s.budget then
    { pop := s.pop * 2, budget := s.budget - s.pop * 2 * unit, spent := s.spent + s.pop * 2 * unit }
  else s

def run : List Nat → Lineage → Lineage
  | [], s => s
  | u :: us, s => run us (spawn u s)

private theorem subAdd {m n : Nat} (h : m ≤ n) : n - m + m = n := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    cases n with
    | zero => exact nomatch h
    | succ n => rw [Nat.succ_sub_succ_eq_sub, Nat.add_succ, ih (Nat.le_of_succ_le_succ h)]

theorem spawn_conserves (u : Nat) (s : Lineage) :
    (spawn u s).budget + (spawn u s).spent = s.budget + s.spent := by
  unfold spawn
  split
  · next h =>
    change (s.budget - s.pop * 2 * u) + (s.spent + s.pop * 2 * u) = _
    rw [Nat.add_comm s.spent, ← Nat.add_assoc, subAdd h]
  · rfl

/-- However many generations run, at whatever unit costs, budget plus spent never changes. -/
theorem run_conserves (us : List Nat) (s : Lineage) :
    (run us s).budget + (run us s).spent = s.budget + s.spent := by
  induction us generalizing s with
  | nil => rfl
  | cons u us ih => simp only [run]; rw [ih, spawn_conserves]

theorem run_budget_never_grows (us : List Nat) (s : Lineage) :
    (run us s).budget ≤ s.budget := by
  induction us generalizing s with
  | nil => exact Nat.le_refl _
  | cons u us ih =>
    have bound : (spawn u s).budget ≤ s.budget := by
      unfold spawn
      split
      · exact Nat.sub_le _ _
      · exact Nat.le_refl _
    exact Nat.le_trans (ih (spawn u s)) bound

/-! ## The bootstrap, and why it cannot certify itself -/

/-- A compiler: faithful, or carrying a taint it passes to whatever compiler it builds. -/
structure Compiler where
  faithful : Bool
  taint : Nat

/-- `h` stands for the digest (sha256 in Temple). It is a parameter: an assumption, not a claim. -/
def mark (c : Compiler) : Nat := if c.faithful then 0 else c.taint

def build (h : Nat → Nat) (src : Nat) (c : Compiler) : Compiler × Nat :=
  ({ faithful := c.faithful, taint := mark c }, h (src + mark c))

def stage2 (h : Nat → Nat) (src : Nat) (c : Compiler) : Compiler × Nat :=
  build h src (build h src c).1

def stage3 (h : Nat → Nat) (src : Nat) (c : Compiler) : Compiler × Nat :=
  build h src (stage2 h src c).1

theorem mark_idem (c : Compiler) :
    mark { faithful := c.faithful, taint := mark c } = mark c := by
  cases c with
  | mk f t => cases f <;> rfl

/-- Every chain reaches a fixed point, faithful or not. -/
theorem fixedPoint_always (h : Nat → Nat) (src : Nat) (c : Compiler) :
    (stage2 h src c).2 = (stage3 h src c).2 := by
  cases c with
  | mk f t => cases f <;> rfl

/-- The kenotic result: self-agreement does not imply faithfulness. -/
theorem fixedPoint_without_faithfulness (h : Nat → Nat) (src : Nat) :
    ∃ c : Compiler, c.faithful = false ∧ (stage2 h src c).2 = (stage3 h src c).2 :=
  ⟨{ faithful := false, taint := 1 }, rfl, fixedPoint_always h src _⟩

def seed : Compiler := { faithful := true, taint := 0 }

private theorem cancelLeft (a b c : Nat) (h : a + b = a + c) : b = c := by
  induction a with
  | zero =>
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | succ a ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.succ.inj h)

/-- An outside witness catches what self-agreement cannot, provided the digest is injective.
Injectivity enters as a premise (a hypothesis about the digest), never as an axiom. -/
theorem diverse_build_detects (h : Nat → Nat) (hinj : ∀ a b, h a = h b → a = b)
    (src : Nat) (c : Compiler) (hf : c.faithful = false) (ht : c.taint ≠ 0) :
    (stage3 h src c).2 ≠ (build h src seed).2 := by
  cases c with
  | mk f t =>
    cases f
    · intro heq
      exact ht (cancelLeft src t 0 (hinj _ _ heq))
    · exact False.elim (Bool.noConfusion hf)

/-! ## Second-order influence keeps every option (norm) -/

def keeps (before after : List String) : Bool :=
  before.all fun o => after.contains o

theorem keeps_sound (before after : List String) (h : keeps before after = true) :
    ∀ o ∈ before, o ∈ after := by
  have allAt (xs : List String) (ok : xs.all (fun o => after.contains o) = true)
      (o : String) (mem : o ∈ xs) : after.contains o = true := by
    induction xs with
    | nil => exact nomatch mem
    | cons a as ih =>
      have p := boolAnd _ _ ok
      cases mem with
      | head => exact p.1
      | tail _ h => exact ih p.2 h
  have containsAt (xs : List String) (o : String) (ok : xs.contains o = true) : o ∈ xs := by
    induction xs with
    | nil => exact Bool.noConfusion ok
    | cons a as ih =>
      change (match o == a with | true => true | false => as.contains o) = true at ok
      cases he : o == a
      · rw [he] at ok
        exact List.Mem.tail a (ih ok)
      · have same : o = a := eq_of_beq he
        subst a
        exact List.Mem.head as
  intro o mem
  exact containsAt after o (allAt before h o mem)

/-! ## A conditional result: a hypothesis as a premise -/

/-- Trust after `k` good events and one betrayal, in whole units, from `start`. -/
def afterBetrayal (start alpha beta k : Nat) : Nat := start + k * alpha - beta

private theorem subAntitone (x a b : Nat) (h : a ≤ b) : x - b ≤ x - a := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih =>
    rw [Nat.sub_succ]
    exact Nat.le_trans (Nat.pred_le _) ih

private theorem addSub (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ, Nat.succ_sub_succ_eq_sub, ih]

/-- IF erosion outweighs the gains (the β ≥ kα hypothesis, a premise here),
THEN one betrayal returns trust to at most where it began. Nothing is claimed without it. -/
theorem betrayal_undoes (start alpha beta k : Nat) (hyp : k * alpha ≤ beta) :
    afterBetrayal start alpha beta k ≤ start := by
  unfold afterBetrayal
  have ht := subAntitone (start + k * alpha) _ _ hyp
  rw [addSub] at ht
  exact ht

end Formation
