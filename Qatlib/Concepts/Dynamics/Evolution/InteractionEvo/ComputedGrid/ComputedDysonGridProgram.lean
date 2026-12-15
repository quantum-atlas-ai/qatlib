/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Evolution.InteractionEvo.MeanDerivGrid.Lemma5DysonSourceParametersHami
public import Qatlib.Concepts.Dynamics.Evolution.CoherentSim.FactorialTaylor.FactorialTaylorSimulation

@[expose] public section

/-!
# Computed Dyson grid parameters and operation counts

This module defines explicit cutoff and grid-size choices for a finite Dyson grid computation.
`computedDysonGridRun` records sampled increments, the truncated strict-sublist sum, and sample
and matrix multiplication counts.

The cutoff satisfies a dyadic factorial-tail estimate and a logarithmic rate bound, providing
parameter data for the analysis of [LowWiebe2018].

## Main statements

* `computedDysonCutoff_tail_and_rate`: the factorial-tail estimate and cutoff rate.
* `computedDysonGridRun_structure`: grid bounds, the approximation identity, and exact operation
  counts.

## References

* [Low and Wiebe, 2018][LowWiebe2018]
-/

set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false
noncomputable section

open Qatlib.Concepts.InteractionEvo.MeanDerivGrid.DysonMeanDerivativeGrid
open Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.CoherentSim.FactorialTaylor

namespace Qatlib.Concepts.InteractionEvo.ComputedGrid
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- The factorial Taylor cutoff at precision parameter `k + 2` used for the Dyson grid
truncation. -/
def computedDysonCutoff (k : ℕ) : ℕ := factorialTaylorCutoff (k + 2)

/-- The maximum of one, the squared computed cutoff, and the ceiling of `16 t² (χ + Λ²) 2^k`. -/
def computedDysonGridSize (t Λ χ : ℝ) (k : ℕ) : ℕ :=
  max (max 1 ((computedDysonCutoff k) ^ 2))
    (Nat.ceil (16 * t ^ 2 * (χ + Λ ^ 2) * (2 : ℝ) ^ k))

/-- Data for a finite Dyson grid computation, including its grid size, cutoff, increments,
approximation, and operation counts. -/
structure ComputedDysonGridRun (I : Type) where
  gridSize : ℕ
  cutoff : ℕ
  increments : List (Matrix I I ℂ)
  approximation : Matrix I I ℂ
  sampleReads : ℕ
  matrixMultiplications : ℕ

/-- Construct the sampled increments and sum their reverse-order sublist products through the
computed cutoff, recording sample reads and matrix multiplications. -/
def computedDysonGridRun {I : Type} [Fintype I] [DecidableEq I]
    (H : ℝ → Matrix I I ℂ) (t Λ χ : ℝ) (k : ℕ) : ComputedDysonGridRun I :=
  let M := computedDysonGridSize t Λ χ k
  let K := computedDysonCutoff k
  let increments := List.ofFn (fun j : Fin M =>
    -((t / (M : ℝ) : ℝ) : ℂ) • (Complex.I • H (t * j.val / M)))
  { gridSize := M
    cutoff := K
    increments := increments
    approximation := ∑ l ∈ Finset.range (K + 1),
      ((increments.reverse.sublistsLen l).map List.prod).sum
    sampleReads := increments.length
    matrixMultiplications := ((List.range (K + 1)).map
      (fun l => l * (increments.reverse.sublistsLen l).length)).sum }

/-- The computed cutoff bounds the factorial tail by `2⁻ᵏ / 2` for `0 ≤ x ≤ log 2` and satisfies
the stated logarithmic rate estimate. These parameter estimates support the Dyson truncation
analysis of [LowWiebe2018]. -/
theorem computedDysonCutoff_tail_and_rate :
    (∀ (k : ℕ) (x : ℝ), 0 ≤  x → x ≤  Real.log 2 →
      (2 : ℝ)*x^(computedDysonCutoff k+1)/(Nat.factorial (computedDysonCutoff k+1):ℝ) ≤
        (1/2:ℝ)^k/2) ∧
    (∃ C m0 : ℕ, 0<C ∧ 2 ≤ m0 ∧ ∀ k : ℕ,m0 ≤ k+2 →
      computedDysonCutoff k*Nat.log 2 (k+2) ≤ C*(k+2)) := by
  constructor
  · intro k x hx hlog
    have hx1 : x ≤ 1 := by
      have h := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)
      linarith
    have hp : x^(computedDysonCutoff k+1) ≤ 1 := pow_le_one₀ hx hx1
    have hf : (2:ℝ)^(k+2) ≤ (Nat.factorial (computedDysonCutoff k+1):ℝ) := by
      exact_mod_cast (factorial_taylor_native_cutoff_and_rate.1 (k+2)).1
    have hfpos : (0:ℝ)<(Nat.factorial (computedDysonCutoff k+1):ℝ) := by positivity
    calc
      _ ≤  2/(Nat.factorial (computedDysonCutoff k+1):ℝ) := by
        exact div_le_div_of_nonneg_right (by linarith) hfpos.le
      _ ≤  2/(2:ℝ)^(k+2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hf
      _ = _ := by
        simp only [pow_add,pow_two,div_pow,one_pow]
        field_simp
  · obtain ⟨C,m0,hC,hm0,hrate⟩ := factorial_taylor_native_cutoff_and_rate.2
    exact ⟨C,m0,hC,hm0,fun k hk => hrate (k+2) hk⟩

/-- The computed run has a positive grid at least the squared cutoff, equals the truncated
strict Dyson sum, uses one sample per grid point, and records `∑ l ≤ K, l * choose M l`
multiplications. This describes the finite grid construction used with [LowWiebe2018]. -/
theorem computedDysonGridRun_structure :
    ∀ (I : Type) [Fintype I] [DecidableEq I]
      (H : ℝ → Matrix I I ℂ) (t Λ χ : ℝ) (k : ℕ),
      let r := computedDysonGridRun H t Λ χ k
      1 ≤ r.gridSize ∧ r.cutoff^2 ≤ r.gridSize ∧ r.cutoff=computedDysonCutoff k ∧
      r.increments.length=r.gridSize ∧ r.sampleReads=r.gridSize ∧
      r.approximation=dysonGridTruncatedSum H t r.gridSize r.cutoff ∧
      r.matrixMultiplications=∑ l ∈ Finset.range (r.cutoff+1),l*Nat.choose r.gridSize l := by
  intro I _ _ H t Λ χ k
  have h1 : 1 ≤ computedDysonGridSize t Λ χ k :=
    (le_max_left 1 ((computedDysonCutoff k)^2)).trans (le_max_left _ _)
  have hK : (computedDysonCutoff k)^2 ≤ computedDysonGridSize t Λ χ k :=
    (le_max_right 1 ((computedDysonCutoff k)^2)).trans (le_max_left _ _)
  refine ⟨h1,hK,rfl,?_,?_,rfl,?_⟩
  · simp [computedDysonGridRun]
  · simp [computedDysonGridRun]
  · simp only [computedDysonGridRun,List.length_sublistsLen,List.length_reverse,List.length_ofFn]
    induction computedDysonCutoff k+1 with
    | zero => simp
    | succ m ih =>
      simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,List.sum_append,
        List.sum_cons,List.sum_nil,add_zero,Finset.sum_range_succ,ih]

end Qatlib.Concepts.InteractionEvo.ComputedGrid
