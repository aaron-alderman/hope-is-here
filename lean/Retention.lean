import BindingLifecycle

namespace Retention
open Addressability

structure Root where
  version : Address
  reason : String
  deriving DecidableEq

structure Witness where
  root : Root
  steps : List Connection
  deriving DecidableEq

structure Path where
  node : Address
  steps : List Connection

inductive Verdict where
  | kept | unretained | unknown
  deriving DecidableEq

structure Answer where
  target : Address
  basis : String
  coverage : Bool
  verdict : Verdict
  witnesses : List Witness
  deriving DecidableEq

def extend (paths : List Path) (edge : Connection) : List Path :=
  match paths.find? (fun path => path.node == edge.consumer) with
  | none => paths
  | some start =>
    if edge.effect == .retaining && !(paths.any (fun path => path.node == edge.target))
    then paths ++ [⟨edge.target, start.steps ++ [edge]⟩] else paths

def pathFrom (root : Root) (target : Address) (edges : List Connection) : Option (List Connection) :=
  let paths := edges.foldl (fun known _ => edges.foldl extend known) [⟨root.version, []⟩]
  (paths.find? (fun path => path.node == target)).map (·.steps)

def walkEnd (edges : List Connection) (start : Address) : List Connection → Option Address
  | [] => some start
  | edge :: rest =>
    if edge.consumer = start ∧ edge.effect = .retaining ∧ edges.any (fun candidate => decide (candidate = edge)) = true
    then walkEnd edges edge.target rest else none

def witnessFor (root : Root) (target : Address) (edges : List Connection) : Option Witness :=
  match pathFrom root target edges with
  | some steps => if walkEnd edges root.version steps = some target then some ⟨root, steps⟩ else none
  | none => none

def verdictFor (coverage : Bool) (reachable : Bool) (witnesses : List Witness) : Verdict :=
  if !witnesses.isEmpty then .kept else if coverage && !reachable then .unretained else .unknown

def explain (roots : List Root) (edges : List Connection) (target : Address) (basis : String)
    (coverage : Bool) : Answer :=
  let witnesses := roots.filterMap (fun root => witnessFor root target edges)
  let reachable := (retained edges (roots.map (·.version))).contains target
  ⟨target, basis, coverage, verdictFor coverage reachable witnesses, witnesses⟩

theorem walk_uses_only_retaining_graph_edges (edges steps : List Connection) (start target : Address)
    (h : walkEnd edges start steps = some target) : ∀ edge ∈ steps, edge ∈ edges ∧ edge.effect = .retaining := by
  induction steps generalizing start with
  | nil => simp
  | cons edge rest ih =>
    simp only [walkEnd] at h
    split at h
    · rename_i checked
      intro item member
      rcases List.mem_cons.mp member with same | tail
      · subst item
        have present : edge ∈ edges := by
          simpa using checked.2.2
        exact ⟨present, checked.2.1⟩
      · exact ih edge.target h item tail
    · cases h

theorem emitted_witness_is_a_checked_walk (root : Root) (target : Address) (edges : List Connection)
    (w : Witness) (h : witnessFor root target edges = some w) :
    w.root = root ∧ walkEnd edges root.version w.steps = some target := by
  unfold witnessFor at h
  split at h
  · split at h
    · rename_i valid
      cases h
      exact ⟨rfl, valid⟩
    · cases h
  · cases h

theorem incomplete_without_witness_is_unknown (reachable : Bool) :
    verdictFor false reachable [] = .unknown := by simp [verdictFor]

theorem witness_keeps_version_even_with_incomplete_coverage (coverage reachable : Bool)
    (w : Witness) (rest : List Witness) : verdictFor coverage reachable (w :: rest) = .kept := by
  simp [verdictFor]

theorem unretained_requires_complete_coverage (coverage reachable : Bool) (paths : List Witness)
    (h : verdictFor coverage reachable paths = .unretained) : coverage = true ∧ reachable = false := by
  cases paths <;> cases coverage <;> cases reachable <;> simp [verdictFor] at h ⊢

def take : Address := ⟨"repair-cafe", "opening-day-training", "take-1"⟩
def shot : Address := ⟨"repair-cafe", "opening-shot", "asset-list-1"⟩
def preview : Address := ⟨"repair-cafe", "catalogue-preview", "preview-1"⟩

def cafeAt (binding : Connection) (takePin : BindingLifecycle.Take) (basis : String)
    (coverage : Bool) (target : Address) : Answer :=
  let roots : List Root := [⟨preview, "Published catalogue preview"⟩, ⟨binding.consumer, "Current room placement"⟩] ++
    (if takePin.active then [⟨take, "Active training take"⟩] else [])
  let signature : Interface := ⟨"CafeRetention/1", "source", "asset"⟩
  let edges := [⟨preview, BindingLifecycle.original, "thumbnail reference", signature, .observing⟩,
    binding, ⟨shot, takePin.target, "exact machine model", signature, .retaining⟩,
    ⟨take, shot, "shot asset list", signature, .retaining⟩]
  explain roots edges target basis coverage

def cafeAtStep (index : Nat) (coverage : Bool) (target : Address) : Answer :=
  match (BindingLifecycle.cafe true)[index]? with
  | some event =>
    let state := event.state
    let basis := s!"cafe-room-{state.revision}"
    match state.snapshot.binding, state.snapshot.take with
    | some binding, some takePin => cafeAt binding takePin basis coverage target
    | _, _ => ⟨target, basis, coverage, .unknown, []⟩
  | none => ⟨target, "missing", coverage, .unknown, []⟩

def cafeAnswers : List Answer :=
  let original := BindingLifecycle.original
  [cafeAtStep 1 true original, cafeAtStep 3 true original, cafeAtStep 3 false original,
    cafeAtStep 8 true original, cafeAtStep 8 false original, cafeAtStep 8 true BindingLifecycle.replacement]

theorem cafe_why_kept_examples :
    cafeAnswers.map (·.verdict) = [.kept, .kept, .kept, .unretained, .unknown, .kept] ∧
    cafeAnswers.map (fun answer => answer.witnesses.map (fun w => w.steps.length)) =
      [[1, 2], [2], [2], [], [], [1]] := by decide

end Retention
