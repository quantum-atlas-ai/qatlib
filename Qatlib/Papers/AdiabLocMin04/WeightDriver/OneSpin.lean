/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One-spin Hamming-weight interpolation

[Reichardt2004], Section 3.1, Eqs. (8)–(10), p. 504, diagonalizes the
single-spin transverse-field path used in the unperturbed Hamming
weight construction. Its eigenvalues have a midpoint minimum gap.
The two real amplitudes of the ground state give normalized weights
after dividing their squares by their common normalization. This
calculation is for independent spins. Section 5.3.1, Eqs. (24)–(26),
also yields a constant-sector recurrence whose two roots at zero
spectral parameter are the squared field and coupling strengths.
Matching sectors and counting spectral gaps require additional arguments.

* [Reichardt, 2004](https://doi.org/10.1145/1007352.1007428)
-/

namespace Qatlib.Papers.AdiabLocMin04

noncomputable section

/-- The gap of the interpolating one-spin Hamiltonian. -/
def spinGap (s : ℝ) : ℝ := Real.sqrt (s ^ 2 + (1 - s) ^ 2)

/-- The matrix of the one-spin Hamiltonian shifted by a trial eigenvalue. -/
def shiftedSpin (s E : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 - s) / 2 - E, -(1 - s) / 2; -(1 - s) / 2, (1 + s) / 2 - E]

/-- The gap squared is the sum of squares of the longitudinal and transverse coefficients. -/
theorem spin_gap_sq (s : ℝ) : spinGap s ^ 2 = s ^ 2 + (1 - s) ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The determinant factors at the two claimed energy levels. -/
theorem shifted_spin_det (s E : ℝ) :
    (shiftedSpin s E).det =
      ((1 - spinGap s) / 2 - E) * ((1 + spinGap s) / 2 - E) := by
  rw [shiftedSpin, Matrix.det_fin_two_of]
  nlinarith only [spin_gap_sq s]

/-- The shifted matrix is singular exactly at one of the two one-spin energies. -/
theorem shifted_spin_singular_iff (s E : ℝ) :
    (shiftedSpin s E).det = 0 ↔ E = (1 - spinGap s) / 2 ∨ E = (1 + spinGap s) / 2 := by
  rw [shifted_spin_det, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  exact or_congr eq_comm eq_comm

/-- The gap at every interpolation parameter is at least the gap at the midpoint. -/
theorem midpoint_minimizes_spin_gap (s : ℝ) : spinGap (1 / 2) ≤ spinGap s := by
  unfold spinGap
  apply Real.sqrt_le_sqrt
  nlinarith only [sq_nonneg (s - 1 / 2)]

/-- The squared minimum gap is exactly one half. -/
theorem midpoint_spin_gap_sq : spinGap (1 / 2) ^ 2 = 1 / 2 := by
  rw [spin_gap_sq]
  norm_num

/-- The sum of the unnormalized ground-state coordinate squares. -/
theorem spin_weight_normalizer (s : ℝ) :
    (1 - s) ^ 2 + (spinGap s + s) ^ 2 = 2 * spinGap s * (spinGap s + s) := by
  nlinarith only [spin_gap_sq s]

/-- The squared coordinates give a probability distribution for a nonnegative schedule. -/
theorem spin_weights_sum_to_one (s : ℝ) (hs : 0 ≤ s) :
    (1 - s) ^ 2 / (2 * spinGap s * (spinGap s + s)) +
      (spinGap s + s) ^ 2 / (2 * spinGap s * (spinGap s + s)) = 1 := by
  have hgap : 0 < spinGap s := by
    have hnorm : 0 < s ^ 2 + (1 - s) ^ 2 := by
      nlinarith only [sq_nonneg (s - 1 / 2)]
    exact Real.sqrt_pos.2 hnorm
  rw [← add_div, spin_weight_normalizer]
  exact div_self (by positivity)

/-- At the starting point the two raw squares sum to two, so normalization is essential. -/
theorem raw_spin_weights_at_start : (1 - (0 : ℝ)) ^ 2 + (spinGap 0 + 0) ^ 2 = 2 := by
  simp [spinGap]
  norm_num

/-- Each squared strength is a root of the zero-parameter sector polynomial. -/
theorem sector_polynomial_at_zero (field coupling x : ℝ) :
    x ^ 2 - (field ^ 2 + coupling ^ 2) * x + (field * coupling) ^ 2 =
      (x - field ^ 2) * (x - coupling ^ 2) := by
  ring

/-- A linear combination of the two root powers solves the constant-sector recurrence. -/
theorem sector_recurrence_at_zero (field coupling a b : ℝ) (k : ℕ) :
    a * (field ^ 2) ^ (k + 2) + b * (coupling ^ 2) ^ (k + 2) =
      (field ^ 2 + coupling ^ 2) *
        (a * (field ^ 2) ^ (k + 1) + b * (coupling ^ 2) ^ (k + 1)) -
      (field * coupling) ^ 2 * (a * (field ^ 2) ^ k + b * (coupling ^ 2) ^ k) := by
  simp only [pow_succ _ (k + 1), pow_succ _ k]
  ring

/-- Beyond the strong-sector threshold, the field-to-coupling ratio is in the decay range. -/
theorem strong_sector_ratio_lt_one (s W : ℝ) (hW : 1 < W)
    (hs : 1 / (1 + W) < s) (hs₁ : s ≤ 1) :
    0 ≤ (1 - s) / (s * W) ∧ (1 - s) / (s * W) < 1 := by
  have hplus : 0 < 1 + W := by linarith
  have hs₀ : 0 < s := (div_pos zero_lt_one hplus).trans hs
  have hdenom : 0 < s * W := mul_pos hs₀ (by linarith)
  refine ⟨div_nonneg (sub_nonneg.mpr hs₁) hdenom.le, ?_⟩
  have hthreshold := (div_lt_iff₀ hplus).mp hs
  apply (div_lt_iff₀ hdenom).mpr
  linarith

end

end Qatlib.Papers.AdiabLocMin04
