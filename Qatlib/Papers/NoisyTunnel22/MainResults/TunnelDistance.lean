/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QuantumInfo.States.Mixed.TraceDistance
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Trace distance for the telegraph-only tunnel model

[Mahdi, Kurt and Altintas][MahdiKurtAltintas2022], Eqs. (8), (11) and (12).
The magnitude of the signed population bias gives the half trace norm of
the diagonal density-state difference. The revival sum is for this pair.
-/

namespace Qatlib.Papers.NoisyTunnel22.MainResults

open scoped ComplexOrder

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- A diagonal qubit with population bias in the physical interval. -/
def biasState (b : ℝ) (hl : -1 ≤ b) (hu : b ≤ 1) : MState (Fin 2) where
  M := HermitianMat.diagonal ℂ ![(1 + b) / 2, (1 - b) / 2]
  nonneg := by
    rw [HermitianMat.zero_le_iff, HermitianMat.diagonal_mat, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> simp [Complex.nonneg_iff] <;> linarith
  tr := by
    rw [HermitianMat.trace_diagonal, Fin.sum_univ_two]
    change (1 + b) / 2 + (1 - b) / 2 = 1
    ring

/-- Such a state has the two Born populations dictated by its bias. -/
theorem bias_state_matrix (b : ℝ) (hl : -1 ≤ b) (hu : b ≤ 1) :
    (biasState b hl hu).m =
      Matrix.diagonal (fun i : Fin 2 => ( (![(1 + b) / 2, (1 - b) / 2] : Fin 2 → ℝ) i : ℂ)) :=
  rfl

private theorem trace_norm_real_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) :
    (Matrix.diagonal fun i => (d i : ℂ)).traceNorm = ∑ i, |d i| := by
  let A : Matrix n n ℂ := Matrix.diagonal fun i => (d i : ℂ)
  have hA : A.IsHermitian := (HermitianMat.diagonal ℂ d).H
  obtain ⟨σ, hs⟩ := hA.eigenvalues_eq_of_unitary_similarity_diagonal
    (U := (1 : Matrix n n ℂ)) (f := d) (one_mem _) (by simp [A])
  rw [Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues hA]
  calc
    _ = ∑ i, |hA.eigenvalues (σ i)| := (Equiv.sum_comp σ (fun i => |hA.eigenvalues i|)).symm
    _ = _ := Finset.sum_congr rfl fun i _ => congrArg abs (congrFun hs i)

/-- Reversing the bias gives two actual density matrices at distance |b|. -/
theorem opposite_bias_trace_distance (b : ℝ) (hl : -1 ≤ b) (hu : b ≤ 1) :
    TrDistance (biasState b hl hu) (biasState (-b) (by linarith) (by linarith)) = |b| := by
  rw [TrDistance, bias_state_matrix, bias_state_matrix]
  have hd :
      Matrix.diagonal (fun i : Fin 2 => (((![(1 + b) / 2, (1 - b) / 2] :
        Fin 2 → ℝ) i) : ℂ)) -
      Matrix.diagonal (fun i : Fin 2 => (((![(1 + -b) / 2, (1 - -b) / 2] :
        Fin 2 → ℝ) i) : ℂ)) =
      Matrix.diagonal (fun i : Fin 2 => (((![b, -b] : Fin 2 → ℝ) i) : ℂ)) := by
    rw [Matrix.diagonal_sub]
    apply congrArg Matrix.diagonal
    funext i
    fin_cases i <;> simp <;> ring
  rw [hd, trace_norm_real_diagonal, Fin.sum_univ_two]
  change (1 / 2 : ℝ) * (|b| + |-b|) = |b|
  rw [abs_neg]
  ring

/-- The signed expression inside the magnitude in the oscillatory branch. -/
def signedBias (ν ω t : ℝ) : ℝ :=
  Real.exp (-ν * t) * (Real.cos (ω * t) + ν / ω * Real.sin (ω * t))

/-- With unit decay and oscillation frequency the signed bias is negative at π. -/
theorem signed_bias_negative_at_pi :
    signedBias 1 1 Real.pi = -Real.exp (-Real.pi) ∧ signedBias 1 1 Real.pi < 0 := by
  have h : signedBias 1 1 Real.pi = -Real.exp (-Real.pi) := by
    simp [signedBias]
  exact ⟨h, h ▸ neg_neg_of_pos (Real.exp_pos _)⟩

/-- At that time the two opposite biases are allowed qubit populations. -/
theorem bias_at_pi_physical : -1 ≤ signedBias 1 1 Real.pi ∧ signedBias 1 1 Real.pi ≤ 1 := by
  rw [signed_bias_negative_at_pi.1]
  have h := Real.exp_lt_one_iff.mpr (neg_neg_of_pos Real.pi_pos)
  have hp := Real.exp_pos (-Real.pi)
  constructor <;> linarith only [h, hp]

/-- The physical diagonal outputs have positive trace distance at the negative-bias time. -/
theorem actual_trace_distance_at_pi :
    TrDistance
      (biasState (signedBias 1 1 Real.pi) bias_at_pi_physical.1 bias_at_pi_physical.2)
      (biasState (-signedBias 1 1 Real.pi) (by linarith [bias_at_pi_physical.2])
        (by linarith [bias_at_pi_physical.1])) = Real.exp (-Real.pi) := by
  rw [opposite_bias_trace_distance, signed_bias_negative_at_pi.1, abs_neg, abs_of_pos (Real.exp_pos _)]

/-- Differentiating the signed oscillatory curve cancels the cosine terms. -/
theorem signed_bias_hasDerivAt (ν ω t : ℝ) (hω : ω ≠ 0) :
    HasDerivAt (signedBias ν ω)
      (-(ω + ν ^ 2 / ω) * Real.exp (-ν * t) * Real.sin (ω * t)) t := by
  have hed : HasDerivAt (fun x : ℝ => -ν * x) (-ν) t := by
    simpa using (hasDerivAt_id t).const_mul (-ν)
  have htd : HasDerivAt (fun x : ℝ => ω * x) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hd := hed.exp.mul (htd.cos.add (htd.sin.const_mul (ν / ω)))
  change HasDerivAt (signedBias ν ω) _ t at hd
  convert hd using 1
  change -(ω + ν ^ 2 / ω) * Real.exp (-ν * t) * Real.sin (ω * t) =
    Real.exp (-ν * t) * (-ν) * (Real.cos (ω * t) + ν / ω * Real.sin (ω * t)) +
    Real.exp (-ν * t) * (-Real.sin (ω * t) * ω + ν / ω * (Real.cos (ω * t) * ω))
  field_simp
  ring

/-- The signed curve has the initial acceleration −(ν²+ω²). -/
theorem signed_bias_initial_curvature (ν ω : ℝ) (hω : ω ≠ 0) :
    deriv (deriv (signedBias ν ω)) 0 = -(ν ^ 2 + ω ^ 2) := by
  have hf : deriv (signedBias ν ω) =
      fun t => -(ω + ν ^ 2 / ω) * Real.exp (-ν * t) * Real.sin (ω * t) :=
    funext fun t => (signed_bias_hasDerivAt ν ω t hω).deriv
  rw [hf]
  have he : HasDerivAt (fun x : ℝ => -ν * x) (-ν) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-ν)
  have ht : HasDerivAt (fun x : ℝ => ω * x) ω 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul ω
  have h := ((he.exp.const_mul (-(ω + ν ^ 2 / ω))).mul ht.sin).deriv
  change deriv (fun t => -(ω + ν ^ 2 / ω) * Real.exp (-ν * t) * Real.sin (ω * t)) 0 = _ at h
  rw [h]
  simp
  field_simp
  ring

/-- The auxiliary y-moment for unit initial population and zero auxiliary moment. -/
def auxiliaryMoment (Δ ν ω t : ℝ) : ℝ :=
  Δ / ω * Real.exp (-ν * t) * Real.sin (ω * t)

/-- The corrected dispersion relation gives the two source equations and their initial values. -/
theorem oscillatory_reduced_solution (Δ ν ω : ℝ) (hω : ω ≠ 0)
    (hfreq : Δ ^ 2 = ν ^ 2 + ω ^ 2) :
    (∀ t, HasDerivAt (signedBias ν ω) (-Δ * auxiliaryMoment Δ ν ω t) t) ∧
    (∀ t, HasDerivAt (auxiliaryMoment Δ ν ω)
      (Δ * signedBias ν ω t - 2 * ν * auxiliaryMoment Δ ν ω t) t) ∧
    signedBias ν ω 0 = 1 ∧ auxiliaryMoment Δ ν ω 0 = 0 := by
  have hcoef : ω + ν ^ 2 / ω = Δ ^ 2 / ω := by
    field_simp
    nlinarith only [hfreq]
  refine ⟨?_, ?_, by simp [signedBias], by simp [auxiliaryMoment]⟩
  · intro t
    convert signed_bias_hasDerivAt ν ω t hω using 1
    rw [hcoef]
    unfold auxiliaryMoment
    ring
  · intro t
    have he : HasDerivAt (fun x : ℝ => -ν * x) (-ν) t := by
      simpa using (hasDerivAt_id t).const_mul (-ν)
    have ht : HasDerivAt (fun x : ℝ => ω * x) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have hd := (he.exp.const_mul (Δ / ω)).mul ht.sin
    change HasDerivAt (auxiliaryMoment Δ ν ω) _ t at hd
    convert hd using 1
    unfold auxiliaryMoment signedBias
    field_simp
    ring

/-- The two-dimensional subblock of Eq. (4) fixes the initial curvature of its population. -/
theorem reduced_ode_initial_curvature (Δ ν : ℝ) (z a : ℝ → ℝ)
    (hz : ∀ t, HasDerivAt z (-Δ * a t) t)
    (ha : HasDerivAt a (Δ * z 0 - 2 * ν * a 0) 0)
    (hz0 : z 0 = 1) (ha0 : a 0 = 0) :
    deriv (deriv z) 0 = -Δ ^ 2 := by
  rw [show deriv z = fun t => -Δ * a t from funext fun t => (hz t).deriv,
    (ha.const_mul (-Δ)).deriv, hz0, ha0]
  ring

/-- The printed frequency at Δ=2 and ν=1 gives the wrong initial curvature for Eq. (4). -/
theorem printed_frequency_fails_reduced_ode (a : ℝ → ℝ) (ha0 : a 0 = 0) :
    ¬ ((∀ t, HasDerivAt (signedBias 1 (-Real.sqrt (2 - 1))) (-(2 : ℝ) * a t) t) ∧
      HasDerivAt a (2 * signedBias 1 (-Real.sqrt (2 - 1)) 0 - 2 * a 0) 0) := by
  rintro ⟨hz, ha⟩
  norm_num at hz ha
  have h₁ := reduced_ode_initial_curvature 2 1 (signedBias 1 (-1)) a
    (fun t => by simpa only [neg_mul] using hz t) (by simpa using ha)
    (by simp [signedBias]) ha0
  have h₂ := signed_bias_initial_curvature 1 (-1) (by norm_num)
  norm_num at h₁ h₂
  linarith only [h₁, h₂]

/-- The integer half-period times are stationary points of the signed curve. -/
theorem peak_stationary (ν ω : ℝ) (hω : ω ≠ 0) (n : ℕ) :
    deriv (signedBias ν ω) ((n : ℝ) * Real.pi / ω) = 0 := by
  rw [(signed_bias_hasDerivAt ν ω _ hω).deriv,
    show ω * ((n : ℝ) * Real.pi / ω) = (n : ℝ) * Real.pi by field_simp,
    Real.sin_nat_mul_pi,mul_zero]

/-- The magnitude at the nth oscillatory extremum is the nth power of the decay ratio. -/
theorem peak_magnitude (ν ω : ℝ) (hω : ω ≠ 0) (n : ℕ) :
    |signedBias ν ω ((n : ℝ) * Real.pi / ω)| = (Real.exp (-(ν * Real.pi / ω))) ^ n := by
  rw [signedBias, show ω * ((n : ℝ) * Real.pi / ω) = (n : ℝ) * Real.pi by field_simp,
    Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
  simp only [mul_zero, add_zero, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow, abs_neg, abs_one, one_pow, mul_one]
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- For positive decay and frequency the positive-index peaks have the geometric revival sum. -/
theorem oscillatory_peak_sum (ν ω : ℝ) (hν : 0 < ν) (hω : 0 < ω) :
    (∑' n : ℕ, |signedBias ν ω (((n + 1 : ℕ) : ℝ) * Real.pi / ω)|) =
      1 / (Real.exp (ν * Real.pi / ω) - 1) := by
  let x := ν * Real.pi / ω
  have hx : 0 < x := div_pos (mul_pos hν Real.pi_pos) hω
  have hr : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  have he : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  simp_rw [peak_magnitude ν ω hω.ne', ← show x = ν * Real.pi / ω from rfl, pow_succ]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (Real.exp_pos _).le hr, Real.exp_neg]
  field_simp [ne_of_gt (Real.exp_pos x), sub_ne_zero.mpr he.ne', sub_ne_zero.mpr hr.ne']

/-- Substitution of the corrected frequency gives the Kubo-number expression in Eq. (12). -/
theorem kubo_peak_sum (Δ ν : ℝ) (hν : 0 < ν) (hΔ : ν < Δ) :
    let ω := Real.sqrt (Δ ^ 2 - ν ^ 2)
    (∑' n : ℕ, |signedBias ν ω (((n + 1 : ℕ) : ℝ) * Real.pi / ω)|) =
      1 / (Real.exp (Real.pi / Real.sqrt ((Δ / ν) ^ 2 - 1)) - 1) := by
  dsimp only
  have hdelta := hν.trans hΔ
  have hd : 0 < Δ ^ 2 - ν ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr hΔ) (add_pos hdelta hν)]
  have hω : 0 < Real.sqrt (Δ ^ 2 - ν ^ 2) := Real.sqrt_pos.2 hd
  have hs : Real.sqrt ((Δ / ν) ^ 2 - 1) = Real.sqrt (Δ ^ 2 - ν ^ 2) / ν := by
    rw [show (Δ / ν) ^ 2 - 1 = (Δ ^ 2 - ν ^ 2) / ν ^ 2 by
      field_simp, Real.sqrt_div hd.le, Real.sqrt_sq_eq_abs, abs_of_pos hν]
  rw [oscillatory_peak_sum ν _ hν hω, hs, div_div_eq_mul_div, mul_comm Real.pi ν]

end
end Qatlib.Papers.NoisyTunnel22.MainResults
