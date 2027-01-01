/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.LocalCircuit
public import Qatlib.Papers.QImagTime19.MainResults.Resource.SampledEvolution
import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-!
# Replaying the measured prefixes

The realized table at each step selects a known local unitary. To
sample the next table one can replay the previous gate lists on a
fresh initial state for each sign. We count each such initial state
and every native gate used in those replays, plus one final output.
The Pauli measurements, preparation of the initial state, and classical
selection and synthesis of gates have separate costs.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.PrefixCost

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped Matrix.Norms.L2Operator
open LocalSupport LocalFilter LatticeSupport CorrelationStep
open Synthesis Sequence EmptySupport
open LocalSolver AdaptiveReadout SampleBudget PauliTable

variable {N : ℕ} {L R q : ℕ} (T : ℕ → Finset (Fin N))

/-- A realization of all sign records, including unused rows after L. -/
abbrev Records (R : ℕ) := ∀ t, Record (T t) R

/-- The local estimate is a function of the measured signs. -/
def matrices (ω : Records T R) : Table T := fun t => estimate (T t) (ω t)

/-- The state seen by the next table really is obtained by applying
the local updates selected by the preceding rows. -/
theorem step (A : Table T) (τ : ℝ) (ω : Records T R) (t : ℕ) (ψ : State (Bits N)) :
    let U := gates T A τ (matrices T ω)
    nextState T A τ t (qiteSeq U ψ t) (ω t) = qiteSeq U ψ (t+1) := rfl

/-- Number of copies used in the measurements before the final output. -/
def samples (R L : ℕ) : ℕ :=
  ∑ t ∈ Finset.range L, Fintype.card (Label (T t) × Fin R)

/-- Gate count for all independently prepared prefixes and the output. -/
def executions (R L : ℕ) (gs : ℕ → List (ReflectionGate N)) : ℕ :=
  (∑ t ∈ Finset.range L, Fintype.card (Label (T t) × Fin R) *
    GateCount (reflectionCompile (schedule gs t))) +
  GateCount (reflectionCompile (schedule gs L))

theorem preparations (hq : ∀ t < L, (T t).card ≤ q) (R : ℕ) :
    samples T R L + 1 ≤ L * (4^q * R) + 1 := by
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ _t ∈ Finset.range L, 4^q * R := by
      apply Finset.sum_le_sum
      intro t ht
      rw [copies]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (hq t (Finset.mem_range.mp ht)))
    _ = _ := by simp

/-- The replay charge is triangular in the number of steps for a
uniform per-step budget. This is additional to the final execution. -/
theorem replay (hq : ∀ t < L, (T t).card ≤ q) (R : ℕ)
    {gs : ℕ → List (ReflectionGate N)}
    (hg : ∀ t ≤ L, GateCount (reflectionCompile (schedule gs t)) ≤ t * gateBudget q) :
    executions T R L gs ≤
      (4^q * R) * ((L * (L-1) / 2) * gateBudget q) + L * gateBudget q := by
  refine Nat.add_le_add ?_ (hg _ le_rfl)
  calc
    _ ≤ ∑ t ∈ Finset.range L, (4^q * R) * (t * gateBudget q) := by
      apply Finset.sum_le_sum
      intro t ht
      have h := Finset.mem_range.mp ht
      rw [copies]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (hq t h)))
        (hg _ h.le)
    _ = _ := by rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_range_id]

/-- The compilation and replay bounds hold for every adaptive history.
No restriction on the measurement outcomes is needed for legality,
support, or the number of gates. -/
theorem every_history (i : Fin N) (A : Table T) (τ : ℝ) (ω : Records T R)
    (hq : ∀ t < L, (T t).card ≤ q) :
    let U := gates T A τ (matrices T ω)
    ∃ gs : ℕ → List (ReflectionGate N),
      (∀ t < L, Implements (U t) (gs t) ∧ Inside (physical i (T t)) (gs t)) ∧
      (∀ t ≤ L, let w := schedule gs t
        reflectionLegal w ∧ QueryCount (reflectionCompile w) = 0 ∧
        GateCount (reflectionCompile w) ≤ t * gateBudget q ∧
        ∀ ψ, output w ψ = qiteSeq U ψ t) ∧
      samples T R L + 1 ≤ L * (4^q * R) + 1 ∧
      executions T R L gs ≤
        (4^q * R) * ((L * (L-1) / 2) * gateBudget q) + L * gateBudget q := by
  intro U
  obtain ⟨gs,hi,hg⟩ := compile_sequence (U := U) i (fun t _ => (update_local _ _ _ _).1) hq
  refine ⟨gs,fun t h => ⟨(hi t h).1,(hi t h).2.1⟩,?_,preparations T hq R,?_⟩
  · intro t ht
    obtain ⟨hl,hc,_,hs,_,he⟩ := hg t ht
    exact ⟨hl,hc,hs,he⟩
  · exact replay T hq R fun t ht => (hg t ht).2.2.2.1

end Qatlib.Papers.QImagTime19.MainResults.Resource.PrefixCost
