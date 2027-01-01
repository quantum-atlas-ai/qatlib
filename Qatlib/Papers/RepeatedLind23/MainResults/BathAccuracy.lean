/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.BathAngles
public import Qatlib.Papers.RepeatedLind23.MainResults.CollisionContraction

@[expose] public section

/-!
# Trace accuracy of qubit preparation with a counted binary rotation word

The precision is rounded up before charging rotations. One CNOT is
charged independently of the number of nonzero rotation instructions.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Preparation

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Concepts.QuantumGibbs.SamplingCost
open Qatlib.Concepts.UnitaryApprox.RotationGates

/-- Density matrix supplied by the counted two-qubit word after discarding its copy. -/
def prepared (w : List ℕ) : Operator 2 :=
  (pureDensity (fun i : Fin 2 × Fin 2 =>
    program w (boolEquivFin2.symm i.1, boolEquivFin2.symm i.2) (false,false))).traceRight

/-- Zero-level probability of the synthesized state. -/
def probability (w : List ℕ) := Real.cos (total w) ^ 2

theorem probability_range (w : List ℕ) : 0 ≤ probability w ∧ probability w ≤ 1 := by
  exact ⟨sq_nonneg _,by unfold probability; nlinarith [Real.sin_sq_add_cos_sq (total w)]⟩

theorem prepared_eq (w : List ℕ) : prepared w = state (probability w) := by
  unfold prepared probability
  rw [program_eq]
  exact marginal _

theorem prepared_density (w : List ℕ) : IsDensityOperator (prepared w) := by
  rw [prepared_eq]
  exact state_density (probability_range w).1 (probability_range w).2

theorem state_difference (p q : ℝ) :
    state p - state q = ((p-q : ℝ) : ℂ) • (state 1 - state 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [state]

theorem state_norm {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) : (state p).traceNorm = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one]
  exact (state_density hp hp').1.traceNorm_eq_trace.trans (state_trace p)

theorem trace_bound (p q : ℝ) : (state p - state q).traceNorm ≤ 2 * |p-q| := by
  rw [state_difference, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (show (1 : ℝ)+1 ≤ 2 by norm_num))
    (abs_nonneg _)
  rw [sub_eq_add_neg]
  refine (Matrix.traceNorm_add_le _ _).trans ?_
  rw [Matrix.traceNorm_neg, state_norm zero_le_one le_rfl, state_norm le_rfl zero_le_one]

theorem probability_error {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (w : List ℕ) :
    |p - probability w| ≤ 2 * |angle p - total w| := by
  have he : p = Real.cos (angle p) ^ 2 := by rw [cos_angle hp', Real.sq_sqrt hp]
  conv_lhs => rw [he,probability, sq_sub_sq, abs_mul]
  refine mul_le_mul ?_ (Real.abs_cos_sub_cos_le _ _) (abs_nonneg _) (by norm_num)
  exact (abs_add_le _ _).trans
    ((add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)).trans (by norm_num))

/-- Number of fractional angle bits, saturated at zero for loose tolerances. -/
def precision (ε : ℝ) := ⌈Real.logb 2 (2 * Real.pi / ε)⌉₊

theorem resolution {ε : ℝ} (he : 0 < ε) :
    4 * (Real.pi / 2 / 2 ^ precision ε) ≤ ε := by
  have h : 2 * Real.pi / ε ≤ (2 : ℝ) ^ precision ε := by
    rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
      (by positivity)]
    exact Nat.le_ceil _
  rw [div_le_iff₀ he] at h
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

/-- A sufficient word of ideal binary rotations and one CNOT for any population. -/
theorem synthesize {p ε : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (he : 0 < ε) :
    ∃ w : List ℕ, w.length + 1 ≤ precision ε + 1 ∧
      (∀ j ∈ w, 1 ≤ j ∧ j ≤ precision ε) ∧ 2 * |p - probability w| ≤ ε ∧
      (state p - prepared w).traceNorm ≤ ε := by
  obtain ⟨w,hl,hb,ha⟩ := binary (precision ε) (angle p) (angle_bounds p).1 (angle_bounds p).2
  have hu : 2 * |p - probability w| ≤ ε := by
    linarith [probability_error hp hp' w, resolution he]
  exact ⟨w,Nat.add_le_add_right hl _,hb,hu,by rw [prepared_eq]; exact (trace_bound _ _).trans hu⟩

theorem synthesize_gibbs (β : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ w : List ℕ, w.length + 1 ≤ precision ε + 1 ∧
      (∀ j ∈ w, 1 ≤ j ∧ j ≤ precision ε) ∧
      (gibbsDensity (lowerᴴ * lower) β - prepared w).traceNorm ≤ ε := by
  obtain ⟨w,hl,hb,_,ha⟩ := synthesize (ground_range β).1.le (ground_range β).2.le he
  exact ⟨w,hl,hb,by rwa [gibbs_number]⟩

end Qatlib.Papers.RepeatedLind23.MainResults.Preparation
