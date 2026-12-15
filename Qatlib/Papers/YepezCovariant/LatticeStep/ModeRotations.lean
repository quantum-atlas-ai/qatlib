/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.YepezCovariant.LatticeStep
public import Qatlib.Foundations.Operator.Matrices.MatrixAlgebra.CliffordWalk.Euler
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Unitary collision and finite-mode quasienergy

[YepezCovariant2011], Eqs. (4a), (18b) and (19)–(21b). The collision axis
is a Hermitian involution even when the streaming phase is nonzero.
Its principal rotation angle is arcsin of the dimensionless mass step.
The on-shell matched step has principal phase arcsin(Eτ), without
replacing that phase by E times the spatial cell.
-/

@[expose] public section

namespace Qatlib.Papers.YepezCovariant

open Qatlib.Papers.YepezCovariant
open Qatlib.Papers.DiracLatGas13.MainResults
open Qatlib.Foundations.MatrixAlgebra.CliffordWalk
open scoped Matrix Matrix.Norms.L2Operator Filter

/-- The phase-adjusted collision axis is Hermitian and squares to identity. -/
theorem collision_axis_laws (a : ℝ) :
    (sigmaX * streamMode a)ᴴ = sigmaX * streamMode a ∧
    (sigmaX * streamMode a) * (sigmaX * streamMode a) = 1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sigmaX, streamMode, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two,
        ← Complex.exp_conj, Complex.conj_I]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (streamMode a), stream_sandwich_flip]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sigmaX, Matrix.mul_apply, Fin.sum_univ_two]

/-- The principal collision is a unitary exponential, including |mτ|=1. -/
theorem collide_as_rotation (a d : ℝ) (hd : |d| ≤ 1) :
    collideMode a d = rotation (sigmaX * streamMode a) (Real.arcsin d) ∧
      collideMode a d ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have h : collideMode a d = rotation (sigmaX * streamMode a) (Real.arcsin d) := by
    rw [rotation_euler _ (collision_axis_laws a).2, Real.cos_arcsin,
      Real.sin_arcsin (abs_le.mp hd).1 (abs_le.mp hd).2]
    rfl
  exact ⟨h, h ▸ rotation_unitary _ (collision_axis_laws a).1 _⟩

/-- A full longitudinal stream-collide step is unitary throughout the
principal mass interval, independent of the finite-grid matching conditions. -/
theorem mode_step_unitary (p m ℓ t : ℝ) (h : |m*t| ≤ 1) :
    modeStep p m ℓ t ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [← stream_collide_eq_mode_step]
  apply (Matrix.unitaryGroup (Fin 2) ℂ).mul_mem _ (collide_as_rotation _ _ h).2
  have hz : sigmaZ * sigmaZ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sigmaZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hherm : sigmaZᴴ = sigmaZ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sigmaZ, Matrix.conjTranspose_apply]
  have heq : streamMode (ℓ*p) = rotation sigmaZ (-(ℓ*p)) := by
    rw [stream_mode_eq_pauli, rotation_euler _ hz, Real.cos_neg, Real.sin_neg, neg_smul,
      sub_neg_eq_add]
  rw [heq]
  exact rotation_unitary _ hherm _

/-- In the on-shell matched mode, the exact logarithmic time multiplying
the continuum Dirac generator is arcsin(Eτ)/E. -/
theorem matched_mode_exponential {p m E ℓ t : ℝ} (hE : 0 < E)
    (hon : E ^ 2 = p ^ 2 + m ^ 2) (hEt : |E*t| ≤ 1)
    (hSin : collisionCosine (m*t) * Real.sin (ℓ*p) = p*t)
    (hCos : collisionCosine (m*t) * Real.cos (ℓ*p) = Real.sqrt (1-(E*t)^2)) :
    streamMode (ℓ*p) * collideMode (ℓ*p) (m*t) =
      NormedSpace.exp ((Real.arcsin (E*t) / E) • diracGenerator p m) := by
  let axis := pauli (-m/E, 0, p/E)
  have haxis : axis * axis = 1 := by
    apply pauli_sq
    dsimp [dot3]
    field_simp
    nlinarith
  have hn : Complex.I • axis = E⁻¹ • diracGenerator p m := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [axis, pauli, sigmaX, sigmaZ, diracGenerator, smul_eq_mul] <;> ring
  have hs : ∀ a : ℝ, a • (Complex.I • axis) = (a / E) • diracGenerator p m := by
    intro a
    rw [hn, smul_smul, div_eq_mul_inv]
  rw [← hs, exp_euler _ haxis, Real.cos_arcsin, Real.sin_arcsin (abs_le.mp hEt).1 (abs_le.mp hEt).2,
    hs, mul_div_cancel_left₀ _ hE.ne', stream_collide_on_grid _ _ _ _ _ hSin hCos]

/-- Repeating the matched finite-cell step multiplies its principal
Dirac time by the exact number of steps. -/
theorem matched_mode_power {p m E ℓ t : ℝ} (n : ℕ) (hE : 0 < E)
    (hon : E ^ 2 = p ^ 2 + m ^ 2) (hEt : |E*t| ≤ 1)
    (hSin : collisionCosine (m*t) * Real.sin (ℓ*p) = p*t)
    (hCos : collisionCosine (m*t) * Real.cos (ℓ*p) = Real.sqrt (1-(E*t)^2)) :
    (streamMode (ℓ*p) * collideMode (ℓ*p) (m*t)) ^ n =
      NormedSpace.exp (((n : ℝ) * (Real.arcsin (E*t) / E)) • diracGenerator p m) := by
  let : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
  rw [matched_mode_exponential hE hon hEt hSin hCos, ← NormedSpace.exp_nsmul,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

/-- The integrated quasienergy time of n equal matched steps converges
to the original physical time as the time step decreases. -/
theorem integrated_time_limit {E T : ℝ} (hE : 0 < E) (hT : 0 < T) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) * (Real.arcsin (E*(T/n)) / E)) Filter.atTop
      (nhds T) := by
  have ha : HasDerivAt Real.arcsin 1 0 := by
    simpa using Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
  have hs := ha.tendsto_slope_zero_right
  have seq : Filter.Tendsto (fun n : ℕ => E * T / (n : ℝ)) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_const_div_atTop_nhds_zero_nat _, ?_⟩
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    exact div_pos (mul_pos hE hT) (by exact_mod_cast hn)
  have h := (hs.comp seq).const_mul T
  rw [mul_one] at h
  apply (Filter.Tendsto.congr' _ h)
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, zero_add, Real.arcsin_zero, sub_zero, smul_eq_mul]
  rw [mul_div_assoc]
  field_simp

/-- At fixed physical time a single matched longitudinal mode converges
in operator norm to Dirac evolution. Matching is required only eventually
along the chosen sequence of spatial cells. -/
theorem matched_mode_limit {p m E T : ℝ} (hE : 0 < E) (hT : 0 < T)
    (hon : E ^ 2 = p ^ 2 + m ^ 2) (ℓ : ℕ → ℝ)
    (hg : ∀ᶠ n : ℕ in Filter.atTop,
      |E*(T/n)| ≤ 1 ∧ collisionCosine (m*(T/n)) * Real.sin (ℓ n * p) = p*(T/n) ∧
      collisionCosine (m*(T/n)) * Real.cos (ℓ n * p) = Real.sqrt (1-(E*(T/n))^2)) :
    Filter.Tendsto (fun n : ℕ => (streamMode (ℓ n*p) * collideMode (ℓ n*p) (m*(T/n))) ^ n)
      Filter.atTop (nhds (NormedSpace.exp (T • diracGenerator p m))) := by
  let : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hcont : Continuous (fun s : ℝ => NormedSpace.exp (s • diracGenerator p m)) := by fun_prop
  apply (hcont.continuousAt.tendsto.comp (integrated_time_limit hE hT)).congr'
  filter_upwards [hg] with n hn
  exact (matched_mode_power n hE hon hn.1 hn.2.1 hn.2.2).symm

end Qatlib.Papers.YepezCovariant
