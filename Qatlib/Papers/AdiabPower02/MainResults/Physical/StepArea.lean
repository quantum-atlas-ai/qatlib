/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.StepDynamics
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integrating the exact right-sampling error over one and all slices

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Set Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I] {T t a b δ : ℝ}
variable {H G U V : ℝ → Matrix I I ℂ}


namespace Comparison

namespace Grid

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Concepts.LchsSimulation.TimeOrdered (orderedEvolution_constant_hamiltonian)
open Qatlib.Foundations.OperatorErrors.OperatorError
open scoped Topology
variable {A B : Matrix I I ℂ} {r j : ℕ}

/-- Excess normalized time from using the right endpoint of each slice. -/
def excess (T : ℝ) (r : ℕ) (s : ℝ) :=
  (⌈(r:ℝ)*s/T⌉₊:ℝ)/r - s/T

/-- The staircase is a difference of monotone functions. -/
theorem integrable (ht : 0 < T) (r : ℕ) (a b : ℝ) :
    IntervalIntegrable (excess T r) volume a b := by
  have h1 : Monotone (fun s : ℝ => (⌈(r:ℝ)*s/T⌉₊:ℝ)/r) := by
    intro x y h
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Nat.ceil_mono (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) ht.le))) (Nat.cast_nonneg _)
  have h2 : Monotone (fun s : ℝ => s/T) :=
    fun _ _ h => div_le_div_of_nonneg_right h ht.le
  exact h1.intervalIntegrable.sub h2.intervalIntegrable

/-- On the j-th interval, the excess has a linear decreasing profile. -/
theorem on_slice {s : ℝ} (ht : 0 < T) (hr : 0 < r) (hs : s ∈ Ioc (mark T r j) (mark T r (j+1))) :
    excess T r s = ((j+1:ℕ):ℝ)/r - s/T := by
  have he := index ht hr hs
  rw [excess,he]

/-- The integral of a single triangular error profile. -/
theorem triangle (ht : 0 < T) (hr : 0 < r) (j : ℕ) :
    (∫ s in mark T r j..mark T r (j+1), excess T r s) = T/(2*(r:ℝ)^2) := by
  have h : mark T r j ≤ mark T r (j+1) := by
    rw [advance]
    exact le_add_of_nonneg_right (by positivity)
  calc
    _ = ∫ s in mark T r j..mark T r (j+1), ((j+1:ℕ):ℝ)/r - s/T := by
      apply intervalIntegral.integral_congr_ae
      rw [uIoc_of_le h]
      exact Eventually.of_forall fun _ hs => on_slice ht hr hs
    _ = _ := by
      have hi : IntervalIntegrable (fun s : ℝ => s/T) volume (mark T r j) (mark T r (j+1)) :=
        (continuous_id.div_const T).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
        intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_div,integral_id]
      unfold mark
      push_cast
      field_simp
      ring

/-- Exact cumulative excess. -/
theorem area (ht : 0 < T) (hr : 0 < r) :
    (∫ s in (0:ℝ)..T, excess T r s) = T/(2*r) := by
  have h := intervalIntegral.sum_integral_adjacent_intervals
    (a := mark T r) (n := r) (fun _ _ => integrable ht r _ _)
  rw [show mark T r 0 = 0 by simp [mark],stop T hr] at h
  rw [← h]
  simp only [triangle ht hr,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp

end Grid

end Comparison

end Qatlib.Papers.AdiabPower02.MainResults.Physical
