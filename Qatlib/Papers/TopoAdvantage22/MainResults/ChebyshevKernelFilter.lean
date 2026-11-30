/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chebyshev filtering of the zero eigenspace

[BerryEtAl2024TDA], Section III.E, Eqs. (41)–(45), uses an even Chebyshev window
to select the two walk phases corresponding to the Hamiltonian's zero eigenvalue.
For a normalized gap `g` in `(0,1)`, the scale is `1 / √(1 - g²)`.
The window acts on the cosine of a walk phase. On a Hermitian contraction we use
the equivalent response at `√(1 - x²)` for each eigenvalue `x`.
The degree bound includes rounding to an even integer. Fourier coefficients, walk
implementation, and the conversion from polynomial degree to calls are separate.

[arXiv:2209.13581v3](https://arxiv.org/abs/2209.13581v3)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.TopoAdvantage22.MainResults

open Polynomial.Chebyshev
open scoped Matrix Matrix.Norms.L2Operator

/-- The scale placing the lower edge of the stopband at Chebyshev argument one. -/
def filterScale (g : ℝ) : ℝ := (Real.sqrt (1 - g ^ 2))⁻¹

/-- The window on the cosine of the walk phase, normalized at the positive endpoint. -/
def chebyshevWindow (d : ℕ) (g x : ℝ) : ℝ :=
  (T ℝ (2 * (d : ℤ))).eval (filterScale g * x) /
    (T ℝ (2 * (d : ℤ))).eval (filterScale g)

/-- The gap threshold has a strictly positive cosine smaller than one. -/
private theorem cosine_threshold (g : ℝ) (hg : 0 < g) (hg' : g < 1) :
    0 < Real.sqrt (1 - g ^ 2) ∧ Real.sqrt (1 - g ^ 2) < 1 := by
  have hsq : g ^ 2 < 1 := by nlinarith
  exact ⟨Real.sqrt_pos.2 (by linarith),
    (Real.sqrt_lt' zero_lt_one).2 (by nlinarith)⟩

/-- The positive gap makes the Chebyshev scale exceed one. -/
private theorem one_lt_filterScale (g : ℝ) (hg : 0 < g) (hg' : g < 1) :
    1 < filterScale g := by
  obtain ⟨hs, hs'⟩ := cosine_threshold g hg hg'
  exact (one_lt_inv₀ hs).2 hs'

/-- The even window is exactly one at both zero-eigenvalue phases, with a uniform stopband
bound equal to the reciprocal endpoint value, as in Eqs. (41) and (43). -/
theorem chebyshev_window_response (d : ℕ) {g : ℝ} (hg : 0 < g) (hg' : g < 1) :
    chebyshevWindow d g 1 = 1 ∧ chebyshevWindow d g (-1) = 1 ∧
      ∀ x : ℝ, |x| ≤ Real.sqrt (1 - g ^ 2) →
        |chebyshevWindow d g x| ≤ ((T ℝ (2 * (d : ℤ))).eval (filterScale g))⁻¹ := by
  have hpos : 0 < (T ℝ (2 * (d : ℤ))).eval (filterScale g) :=
    zero_lt_one.trans_le (one_le_eval_T_real _ (one_lt_filterScale g hg hg').le)
  have heven : Even (2 * (d : ℤ)) := ⟨d, two_mul _⟩
  refine ⟨by simp [chebyshevWindow, hpos.ne'], ?_, ?_⟩
  · rw [chebyshevWindow, mul_neg_one, T_eval_neg, Int.negOnePow_even _ heven]
    simp [hpos.ne']
  · intro x hx
    have hs := (cosine_threshold g hg hg').1
    have harg : |filterScale g * x| ≤ 1 := by
      rw [abs_mul, filterScale, abs_of_pos (inv_pos.mpr hs), inv_mul_eq_div]
      exact (div_le_one hs).2 hx
    rw [chebyshevWindow, abs_div, abs_of_pos hpos, ← one_div]
    exact div_le_div_of_nonneg_right (abs_eval_T_real_le_one _ harg) hpos.le

/-- On phases with sine of magnitude at least the normalized gap, the cosine lies in the
window's stopband. This includes both signs of the phase and both signs of its cosine. -/
theorem chebyshev_window_phase_bound (d : ℕ) {g φ : ℝ} (hg : 0 < g) (hg' : g < 1)
    (hφ : g ≤ |Real.sin φ|) :
    |chebyshevWindow d g (Real.cos φ)| ≤
      ((T ℝ (2 * (d : ℤ))).eval (filterScale g))⁻¹ := by
  apply (chebyshev_window_response d hg hg').2.2
  apply (Real.le_sqrt (abs_nonneg _) (by nlinarith)).2
  rw [sq_abs]
  have hsq := sq_le_sq' (show -|Real.sin φ| ≤ g by linarith [abs_nonneg (Real.sin φ)]) hφ
  rw [sq_abs] at hsq
  nlinarith [Real.sin_sq_add_cos_sq φ]

/-- For a gap `g` in `(0,1)`, the hyperbolic angle of the window scale is at least `g`. -/
private theorem gap_le_arcosh_scale {g : ℝ} (hg : 0 < g) (hg' : g < 1) :
    g ≤ Real.arcosh (filterScale g) := by
  let s := Real.sqrt (1 - g ^ 2)
  have hs : 0 < s := (cosine_threshold g hg hg').1
  have hs_sq : s ^ 2 = 1 - g ^ 2 := Real.sq_sqrt (by nlinarith)
  have hroot : Real.sqrt (filterScale g ^ 2 - 1) = g / s := by
    apply (Real.sqrt_eq_iff_eq_sq
      (by nlinarith [one_lt_filterScale g hg hg']) (div_nonneg hg.le hs.le)).2
    change s⁻¹ ^ 2 - 1 = (g / s) ^ 2
    field_simp [hs.ne']
    nlinarith
  have hexp : Real.exp (2 * Real.arcosh (filterScale g)) = (1 + g) / (1 - g) := by
    rw [two_mul, Real.exp_add, ← sq, Real.exp_arcosh (one_lt_filterScale g hg hg').le, hroot]
    change (s⁻¹ + g / s) ^ 2 = (1 + g) / (1 - g)
    field_simp [hs.ne', show 1 - g ≠ 0 by linarith]
    linear_combination -hs_sq
  have hden : 0 < 1 - g := by linarith
  have hlog := Real.le_log_one_add_of_nonneg (x := 2 * g / (1 - g)) (by positivity)
  have hsum : 1 + 2 * g / (1 - g) = (1 + g) / (1 - g) := by
    field_simp [hden.ne']
    ring
  have hquot : 2 * (2 * g / (1 - g)) / (2 * g / (1 - g) + 2) = 2 * g := by
    have : 2 * g / (1 - g) + 2 ≠ 0 := by positivity
    field_simp [hden.ne']
    ring
  rw [hquot, hsum, ← hexp, Real.log_exp] at hlog
  linarith

/-- Eq. (44) with an even degree: one degree works uniformly over the entire stopband.
The additive two is the cost of rounding half the real-valued degree budget up. -/
theorem exists_even_filter_degree {g ε : ℝ} (hg : 0 < g) (hg' : g < 1)
    (hε : 0 < ε) (hε' : ε < 1) :
    ∃ d : ℕ, 0 < d ∧ (2 * (d : ℝ)) < Real.log (2 / ε) / g + 2 ∧
      ((T ℝ (2 * (d : ℤ))).eval (filterScale g))⁻¹ ≤ ε := by
  let q := Real.log (2 / ε) / (2 * g)
  have hlog : 0 < Real.log (2 / ε) := Real.log_pos ((lt_div_iff₀ hε).2 (by linarith))
  have hq : 0 < q := by dsimp [q]; positivity
  let d := ⌈q⌉₊
  have hceil : q ≤ (d : ℝ) := Nat.le_ceil q
  have hd : 0 < d := Nat.cast_pos.mp (hq.trans_le hceil)
  refine ⟨d, hd, ?_, ?_⟩
  · have hlt : (d : ℝ) < q + 1 := Nat.ceil_lt_add_one hq.le
    have heq : 2 * q = Real.log (2 / ε) / g := by dsimp [q]; ring
    linarith
  · have hangle := gap_le_arcosh_scale hg hg'
    have hbase : Real.log (2 / ε) ≤ (2 * (d : ℝ)) * g := by
      have := (div_le_iff₀ (show 0 < 2 * g by positivity)).1 hceil
      linarith
    have harg : Real.log (2 / ε) ≤ (2 * (d : ℝ)) * Real.arcosh (filterScale g) :=
      hbase.trans (mul_le_mul_of_nonneg_left hangle (by positivity))
    rw [← Real.cosh_arcosh (one_lt_filterScale g hg hg').le, T_real_cosh]
    push_cast
    rw [inv_le_comm₀ (Real.cosh_pos _) hε]
    have hexp := Real.exp_le_exp.mpr harg
    rw [Real.exp_log (by positivity)] at hexp
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(2 * (d : ℝ) * Real.arcosh (filterScale g))),
      show 2 * ε⁻¹ = 2 / ε by rw [div_eq_mul_inv]]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Apply the even window in the eigenbasis of a Hermitian matrix. The square root is
the magnitude of the walk-phase cosine for each normalized Hamiltonian eigenvalue. -/
def filteredMatrix {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (d : ℕ) (g : ℝ) :
    Matrix ι ι ℂ :=
  Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
    (Matrix.diagonal fun i ↦ (chebyshevWindow d g (Real.sqrt (1 - hA.eigenvalues i ^ 2)) : ℂ))

/-- The spectral projector onto the zero eigenspace, expressed in the Hermitian eigenbasis. -/
def zeroSpectralProjector {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : Matrix ι ι ℂ :=
  Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
    (Matrix.diagonal fun i ↦ if hA.eigenvalues i = 0 then 1 else 0)

/-- The zero spectral projector fixes precisely the vectors in the kernel of the matrix. -/
theorem zero_spectral_projector_fixes_iff {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (v : ι → ℂ) :
    zeroSpectralProjector hA *ᵥ v = v ↔ A *ᵥ v = 0 := by
  let u := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hA.eigenvectorUnitary
  let a : ι → ℂ := fun i ↦ hA.eigenvalues i
  let p : ι → ℂ := fun i ↦ if hA.eigenvalues i = 0 then 1 else 0
  let D := Matrix.diagonal a
  let P := Matrix.diagonal p
  let R := Matrix.diagonal fun i ↦ (a i)⁻¹
  have hdiag : A = u D := hA.spectral_theorem
  have hproj : zeroSpectralProjector hA = u P := rfl
  have hDP : D * P = 0 := by
    dsimp only [D, P]
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
    congr 1
    funext i
    by_cases h : hA.eigenvalues i = 0 <;> simp [a, p, h]
  have hRD : P + R * D = 1 := by
    dsimp only [P, R, D]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_add, ← Matrix.diagonal_one]
    congr 1
    funext i
    by_cases h : hA.eigenvalues i = 0 <;> simp [a, p, h]
  constructor
  · intro hv
    rw [← hv, Matrix.mulVec_mulVec, hproj, hdiag, ← map_mul, hDP, map_zero,
      Matrix.zero_mulVec]
  · intro hv
    have h := congrArg (fun M : Matrix ι ι ℂ ↦ M *ᵥ v) (congrArg u hRD)
    rw [map_add, map_mul, map_one, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ← hdiag, hv, Matrix.mulVec_zero, add_zero, Matrix.one_mulVec, ← hproj] at h
    exact h

/-- For a normalized Hermitian matrix with all nonzero eigenvalues separated from zero by
`g`, the window approximates the zero spectral projector in the Euclidean operator norm.
The bound does not depend on the dimension or the multiplicity of the zero eigenvalue. -/
theorem filtered_matrix_error {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (d : ℕ)
    {g : ℝ} (hg : 0 < g) (hg' : g < 1)
    (hgap : ∀ i, hA.eigenvalues i = 0 ∨ g ≤ |hA.eigenvalues i|) :
    ‖filteredMatrix hA d g - zeroSpectralProjector hA‖ ≤
      ((T ℝ (2 * (d : ℤ))).eval (filterScale g))⁻¹ := by
  let u := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hA.eigenvectorUnitary
  let w : ι → ℂ := fun i ↦ (chebyshevWindow d g (Real.sqrt (1 - hA.eigenvalues i ^ 2)) : ℂ)
  let p : ι → ℂ := fun i ↦ if hA.eigenvalues i = 0 then 1 else 0
  change ‖u (Matrix.diagonal w) - u (Matrix.diagonal p)‖ ≤ _
  rw [← map_sub, Matrix.diagonal_sub w p]
  dsimp only [u]
  simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  have hpos : 0 < (T ℝ (2 * (d : ℤ))).eval (filterScale g) :=
    zero_lt_one.trans_le (one_le_eval_T_real _ (one_lt_filterScale g hg hg').le)
  apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hpos.le)).2
  intro i
  change ‖w i - p i‖ ≤ _
  rcases hgap i with hz | hi
  · simpa [w, p, hz, (chebyshev_window_response d hg hg').1] using
      (inv_nonneg.mpr hpos.le)
  · have hn : hA.eigenvalues i ≠ 0 := by
      intro h
      rw [h, abs_zero] at hi
      exact (not_le_of_gt hg) hi
    have hsq := sq_le_sq' (show -|hA.eigenvalues i| ≤ g by
      linarith [abs_nonneg (hA.eigenvalues i)]) hi
    rw [sq_abs] at hsq
    have hroot : |Real.sqrt (1 - hA.eigenvalues i ^ 2)| ≤ Real.sqrt (1 - g ^ 2) := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (by linarith)
    simpa [w, p, hn, Complex.norm_real, Real.norm_eq_abs] using
      (chebyshev_window_response d hg hg').2.2 _ hroot

/-- The rounded degree budget of Eq. (44) gives one window that approximates the zero
eigenspace projector of every finite Hermitian contraction with the prescribed gap. -/
theorem exists_uniform_kernel_filter {g ε : ℝ} (hg : 0 < g) (hg' : g < 1)
    (hε : 0 < ε) (hε' : ε < 1) :
    ∃ d : ℕ, 0 < d ∧ (2 * (d : ℝ)) < Real.log (2 / ε) / g + 2 ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian),
        (∀ i, hA.eigenvalues i = 0 ∨ g ≤ |hA.eigenvalues i|) →
        ‖filteredMatrix hA d g - zeroSpectralProjector hA‖ ≤ ε := by
  obtain ⟨d, hd, hbudget, herror⟩ := exists_even_filter_degree hg hg' hε hε'
  exact ⟨d, hd, hbudget, fun hA hgap ↦ (filtered_matrix_error hA d hg hg' hgap).trans herror⟩

end Qatlib.Papers.TopoAdvantage22.MainResults
