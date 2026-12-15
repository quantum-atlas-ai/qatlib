/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NestedQWalk12.WalkFramework.CachedStateTransitions
public import Qatlib.Concepts.Circuit.Words.QueryWordCore.AdjointCircuits
public import Mathlib.Tactic.Ring

/-!
# Compiled checking and queries of a two-level walk

An inner decision word computes the outer mark in an answer register.
Conjugating its sign gate returns the answer register and the entire
inner cache to their initialized values. Exact counts come from the
evaluated query words, including inverse calls, with cache setup paid
once for all outer rounds.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Papers.NestedQWalk12.WalkFramework

namespace Qatlib.Papers.NestedQWalk12.QueryCompiler

variable {U V D : Type*} [Fintype U] [Fintype V] [Fintype D]
  [DecidableEq U] [DecidableEq V] [DecidableEq D]

local notation "Register" => CacheRegister

/-- The phase sign associated with a Boolean answer. -/
def phaseSign (b : Bool) : ℂ := if b then -1 else 1

/-- The fixed answer gate is independent of the input oracle. -/
def answerPhase : Matrix (Register U V D) (Register U V D) ℂ :=
  diagonal fun x => phaseSign x.2.2.2

/-- The diagonal answer gate is unitary. -/
theorem answer_phase_unitary :
    (answerPhase : Matrix (Register U V D) (Register U V D) ℂ) ∈
      Matrix.unitaryGroup (Register U V D) ℂ := by
  classical
  have hdiag : (answerPhase : Matrix (Register U V D) (Register U V D) ℂ)ᴴ = answerPhase := by
    ext i j
    by_cases hij : i = j
    · subst j
      cases h : i.2.2.2 <;> simp [answerPhase, Matrix.conjTranspose_apply, phaseSign, h]
    · simp [answerPhase, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne, hij, Ne.symm hij]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hdiag, answerPhase,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext x
  cases x.2.2.2 <;> simp [phaseSign]

/-- A computed answer in each cached branch applies its sign to the outer amplitude. -/
theorem answer_phase_on_cache (π : V → ℂ) (data : U → V → D) (α : U → ℂ)
    (answer : U → Bool) :
    answerPhase *ᵥ cacheState π data α answer =
      cacheState π data (fun u => phaseSign (answer u) * α u) answer := by
  funext x
  rw [answerPhase, Matrix.mulVec_diagonal]
  simp only [cacheState]
  split
  · rename_i h
    rw [h.2]
    exact (mul_assoc _ _ _).symm
  · simp

/-- The compiled outer check computes the inner decision, applies the
fixed answer gate, and uncomputes the decision. The rightmost word acts first. -/
def cachedCheckWord (innerDecision : List (AdjointStep (Register U V D))) :
    List (AdjointStep (Register U V D)) :=
  adjointCircuit innerDecision ++ [.gate answerPhase] ++ innerDecision

omit [Fintype U] [Fintype V] [Fintype D] in
/-- The check charges every forward and inverse query of the inner
decision, and exactly one additional fixed phase gate. -/
theorem cached_check_word_cost (innerDecision : List (AdjointStep (Register U V D))) :
    adjointQueryCount (cachedCheckWord innerDecision) = 2 * adjointQueryCount innerDecision ∧
    adjointGateCount (cachedCheckWord innerDecision) = 2 * adjointGateCount innerDecision + 1 := by
  simp only [cachedCheckWord, adjointQueryCount_append, adjointQueryCount_adjointCircuit,
    adjointQueryCount, adjointGateCount_append, adjointGateCount_adjointCircuit, adjointGateCount]
  omega

/-- Compute, phase and uncompute implement the outer marking reflection
on the full coherent cached subspace. The decision word has to compute
the Boolean existence predicate for each branch. -/
theorem cached_check_word_action
    (oracle : Matrix (Register U V D) (Register U V D) ℂ)
    (hOracle : oracle ∈ Matrix.unitaryGroup (Register U V D) ℂ)
    (innerDecision : List (AdjointStep (Register U V D)))
    (hinner : WellFormedAdjointCircuit innerDecision)
    (π : V → ℂ) (data : U → V → D) (mark : U → V → Bool)
    (hcompute : ∀ α, evaluate oracle innerDecision *ᵥ cacheState π data α (fun _ => false) =
      cacheState π data α (outerMark mark))
    (α : U → ℂ) :
    evaluate oracle (cachedCheckWord innerDecision) *ᵥ cacheState π data α (fun _ => false) =
      cacheState π data (fun u => phaseSign (outerMark mark u) * α u) (fun _ => false) := by
  have hinv : (evaluate oracle innerDecision)ᴴ * evaluate oracle innerDecision = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (hinner.evaluate_unitary hOracle)
  simp only [cachedCheckWord, evaluate_append, evaluate_adjointCircuit, evaluate,
    instructionMatrix, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  rw [hcompute, answer_phase_on_cache, ← hcompute, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]

/-- A cache route immediately followed by a nested marking check
preserves the common inner state and reinitializes the answer bit. -/
theorem update_then_cached_check
    (oracle : Matrix (Register U V D) (Register U V D) ℂ)
    (hOracle : oracle ∈ Matrix.unitaryGroup (Register U V D) ℂ)
    (innerDecision : List (AdjointStep (Register U V D)))
    (hinner : WellFormedAdjointCircuit innerDecision)
    (π : V → ℂ) (data : U → V → D) (mark : U → V → Bool)
    (hcompute : ∀ α, evaluate oracle innerDecision *ᵥ cacheState π data α (fun _ => false) =
      cacheState π data α (outerMark mark))
    (p : Equiv.Perm U) (move : U → V → Equiv.Perm D)
    (hmove : ∀ u v, move u v (data u v) = data (p u) v)
    (α : U → ℂ) :
    evaluate oracle (cachedCheckWord innerDecision ++ [.gate (cacheUpdate p move)]) *ᵥ
        cacheState π data α (fun _ => false) =
      cacheState π data (fun u => phaseSign (outerMark mark u) * α (p.symm u))
        (fun _ => false) := by
  simp only [evaluate_append, evaluate, instructionMatrix, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  rw [cache_update_state p move π data α _ hmove]
  exact cached_check_word_action oracle hOracle innerDecision hinner π data mark hcompute _

/-- Repeat a scheduled oracle word the given number of times. -/
def repeatWord {H : Type*} (word : List (AdjointStep H)) : ℕ → List (AdjointStep H)
  | 0 => []
  | n + 1 => word ++ repeatWord word n

/-- Query cost adds once per repeated word. -/
theorem repeatWord_queryCount {H : Type*} (word : List (AdjointStep H)) (n : ℕ) :
    adjointQueryCount (repeatWord word n) = n * adjointQueryCount word := by
  induction n with
  | zero => simp [repeatWord, adjointQueryCount]
  | succ n ih => simp [repeatWord, ih, Nat.succ_mul, Nat.add_comm]

/-- Every prefix of repeated cache-routing and checking rounds acts only
on the outer amplitudes. The same prepared inner state is available
after each prefix. -/
theorem repeated_cached_phase_transition
    (oracle : Matrix (Register U V D) (Register U V D) ℂ)
    (hOracle : oracle ∈ Matrix.unitaryGroup (Register U V D) ℂ)
    (innerDecision : List (AdjointStep (Register U V D)))
    (hinner : WellFormedAdjointCircuit innerDecision)
    (π : V → ℂ) (data : U → V → D) (mark : U → V → Bool)
    (hcompute : ∀ α, evaluate oracle innerDecision *ᵥ cacheState π data α (fun _ => false) =
      cacheState π data α (outerMark mark))
    (p : Equiv.Perm U) (move : U → V → Equiv.Perm D)
    (hmove : ∀ u v, move u v (data u v) = data (p u) v)
    (α : U → ℂ) (n : ℕ) :
    let step (f : U → ℂ) (u : U) := phaseSign (outerMark mark u) * f (p.symm u)
    let round := cachedCheckWord innerDecision ++ [.gate (cacheUpdate p move)]
    evaluate oracle (repeatWord round n) *ᵥ cacheState π data α (fun _ => false) =
      cacheState π data ((step^[n]) α) (fun _ => false) := by
  dsimp only
  induction n with
  | zero => simp [repeatWord, evaluate]
  | succ n ih =>
    rw [repeatWord, evaluate_append, ← Matrix.mulVec_mulVec, ih,
      update_then_cached_check oracle hOracle innerDecision hinner π data mark hcompute p move hmove,
      Function.iterate_succ_apply']

/-- Assemble the outer search with a once-only setup, explicit outer
updates, and repeated inner rounds of updates and probes. -/
def nestedSearchWord
    (setup outerUpdate innerUpdate innerProbe : List (AdjointStep (Register U V D)))
    (outerRounds outerSteps innerRounds innerSteps : ℕ) : List (AdjointStep (Register U V D)) :=
  let inner := repeatWord (innerProbe ++ repeatWord innerUpdate innerSteps) innerRounds
  let outer := cachedCheckWord inner ++ repeatWord outerUpdate outerSteps
  repeatWord outer outerRounds ++ setup

omit [Fintype U] [Fintype V] [Fintype D] in
/-- The compiled schedule charges setup once. Each outer round charges
its forward updates and the compute-uncompute cost of its inner search. -/
theorem nested_search_word_query_count
    (setup outerUpdate innerUpdate innerProbe : List (AdjointStep (Register U V D)))
    (outerRounds outerSteps innerRounds innerSteps : ℕ) :
    adjointQueryCount (nestedSearchWord setup outerUpdate innerUpdate innerProbe
        outerRounds outerSteps innerRounds innerSteps) =
      adjointQueryCount setup + outerRounds * (outerSteps * adjointQueryCount outerUpdate +
        2 * innerRounds * (innerSteps * adjointQueryCount innerUpdate +
          adjointQueryCount innerProbe)) := by
  simp only [nestedSearchWord, adjointQueryCount_append, repeatWord_queryCount, cached_check_word_cost]
  ring

end Qatlib.Papers.NestedQWalk12.QueryCompiler
