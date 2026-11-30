/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Phase detection and reflection error

On a walk eigenphase the zero Fourier outcome has the normalized
geometric-sum amplitude. A phase calibration error decreases the
usable chordal gap by at most that error. Coherent phase detection,
a sign change and uncomputation turn the resulting leakage bound into
a reflection error on the same joint state.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace Qatlib.Concepts.ReflectAgents.ApproxBudget

/-- The eigenvalue on the unit circle with phase `θ`. -/
def phaseValue (θ : ℝ) : ℂ := Complex.exp (Complex.I * θ)

/-- Amplitude of the all-zero Fourier readout for one clock register. -/
def zeroFourierAmplitude (M : ℕ) (θ : ℝ) : ℂ :=
  (∑ j ∈ Finset.range M, phaseValue θ ^ j) / (M : ℂ)

/-- An exactly zero phase is accepted by every nonempty clock. -/
theorem zeroFourierAmplitude_zero {M : ℕ} (hM : 0 < M) :
    zeroFourierAmplitude M 0 = 1 := by
  simp [zeroFourierAmplitude, phaseValue, Nat.ne_of_gt hM]

/-- Angular calibration in radians bounds the displacement of the walk eigenvalue. -/
theorem norm_phaseValue_sub_le (θ φ : ℝ) :
    ‖phaseValue θ - phaseValue φ‖ ≤ |θ - φ| := by
  have h : phaseValue θ - phaseValue φ =
      phaseValue φ * (phaseValue (θ - φ) - 1) := by
    unfold phaseValue
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul]
  have hunit (s : ℝ) : ‖phaseValue s‖ = 1 := by
    simp [phaseValue]
  rw [hunit, one_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- The norm of the zero-readout amplitude is controlled by the actual chordal gap. -/
theorem zeroFourierAmplitude_norm_le {M : ℕ} (hM : 0 < M) {θ g : ℝ}
    (hg : 0 < g) (hgap : g ≤ ‖phaseValue θ - 1‖) :
    ‖zeroFourierAmplitude M θ‖ ≤ 2 / ((M : ℝ) * g) := by
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hgeom := congrArg norm (geom_sum_mul (phaseValue θ) M)
  rw [norm_mul] at hgeom
  have hunit : ‖phaseValue θ‖ = 1 := by
    simp [phaseValue]
  have hnum : ‖phaseValue θ ^ M - 1‖ ≤ 2 := by
    calc
      _ ≤ ‖phaseValue θ ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hunit, one_pow, norm_one]; norm_num
  unfold zeroFourierAmplitude
  rw [norm_div, Complex.norm_natCast]
  apply (le_div_iff₀ (mul_pos hM' hg)).mpr
  rw [div_mul_eq_mul_div, mul_comm (M : ℝ), ← mul_assoc, mul_div_cancel_right₀ _ hM'.ne']
  calc
    _ ≤ ‖∑ j ∈ Finset.range M, phaseValue θ ^ j‖ * ‖phaseValue θ - 1‖ :=
      mul_le_mul_of_nonneg_left hgap (norm_nonneg _)
    _ ≤ 2 := hgeom.trans_le hnum

/-- Calibration leaves a positive usable gap when the unperturbed gap exceeds
the phase error. The exponent counts coherent copies of the detector. -/
theorem repeated_phase_leakage {M : ℕ} (hM : 0 < M) (r : ℕ)
    {θ φ gap ε : ℝ} (hgap : gap ≤ ‖phaseValue θ - 1‖)
    (hcal : |θ - φ| ≤ ε) (hε : ε < gap) :
    ‖zeroFourierAmplitude M φ ^ r‖ ≤ (2 / ((M : ℝ) * (gap - ε))) ^ r := by
  have htri : ‖phaseValue θ - 1‖ ≤ ‖phaseValue θ - phaseValue φ‖ + ‖phaseValue φ - 1‖ := by
    rw [← sub_add_sub_cancel (phaseValue θ) (phaseValue φ) 1]
    exact norm_add_le _ _
  have hgap' : gap - ε ≤ ‖phaseValue φ - 1‖ := by
    linarith [hcal, norm_phaseValue_sub_le θ φ]
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (zeroFourierAmplitude_norm_le hM (sub_pos.mpr hε) hgap') r

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The coherent detector, sign kick and inverse detector on one joint state. -/
def phaseKick (U : E ≃ₗᵢ[ℂ] E) (project : E →ₗ[ℂ] E) (x : E) : E :=
  U.symm ((2 : ℂ) • project (U x) - U x)

/-- On a nonstationary component the phase kick differs from a minus sign by
exactly twice the amplitude in the all-zero detector subspace. -/
theorem phaseKick_nonstationary_error (U : E ≃ₗᵢ[ℂ] E) (project : E →ₗ[ℂ] E) (x : E) :
    ‖phaseKick U project x + x‖ = 2 * ‖project (U x)‖ := by
  calc
    _ = ‖U.symm (((2 : ℂ) • project (U x) - U x) + U x)‖ := by
      rw [map_add, U.symm_apply_apply, phaseKick]
    _ = _ := by
      rw [sub_add_cancel, LinearIsometryEquiv.norm_map, norm_smul]
      norm_num

/-- An exactly accepted stationary component is fixed by the phase kick. -/
theorem phaseKick_of_stationary (U : E ≃ₗᵢ[ℂ] E)
    (project : E →ₗ[ℂ] E) (x : E) (hx : project (U x) = U x) :
    phaseKick U project x = x := by
  rw [phaseKick, hx, two_smul, add_sub_cancel_right, U.symm_apply_apply]

/-- A calibrated phase detector supplies a uniform one-call error on a unit
eigenphase input when the projected detector amplitude is the product of
its independent clock amplitudes. -/
theorem phaseKick_calibrated_error (U : E ≃ₗᵢ[ℂ] E) (project : E →ₗ[ℂ] E) (x : E)
    {M r : ℕ} (hM : 0 < M) {θ φ g ε : ℝ}
    (hgap : g ≤ ‖phaseValue θ - 1‖) (hcal : |θ - φ| ≤ ε) (hε : ε < g)
    (hread : ‖project (U x)‖ = ‖zeroFourierAmplitude M φ ^ r‖) :
    ‖phaseKick U project x + x‖ ≤ 2 * (2 / ((M : ℝ) * (g - ε))) ^ r := by
  rw [phaseKick_nonstationary_error, hread]
  exact mul_le_mul_of_nonneg_left (repeated_phase_leakage hM r hgap hcal hε) (by norm_num)

end Qatlib.Concepts.ReflectAgents.ApproxBudget
