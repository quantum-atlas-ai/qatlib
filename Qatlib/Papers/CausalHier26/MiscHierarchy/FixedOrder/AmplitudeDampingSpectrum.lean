/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.CausalHier26.MiscHierarchy.Model.AmplitudeDamping
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# The amplitude-damping variational spectrum

[ZhuEtAl2026CausalClass], Corollary 4.2 and Lemmas 4.5 and E.2
([arXiv:2609.08639v1](https://arxiv.org/abs/2609.08639v1)).
The fixed-order variational objective and its four-dimensional Euclidean Rayleigh
problem have the same maximum. Identifying the variational value with the
channel-level fixed-order SDP requires a separate proof.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.CausalHier26.MiscHierarchy.FixedOrder

open Qatlib.Papers.CausalHier26.MiscHierarchy.Model Matrix WithLp
open scoped RealInnerProductSpace

private abbrev Space := EuclideanSpace ℝ (Fin 4)

/-- Expand the squared Euclidean norm in the four coordinates. -/
private theorem norm_coordinates (v : Space) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]

/-- Expand the Rayleigh numerator of the symmetric amplitude-damping matrix. -/
private theorem form_coordinates (ε : ℝ) (v : Space) :
    ⟪(Hmat ε).toEuclideanLin v, v⟫ =
      2 * s ε * (v 0 * v 2 + s ε * v 1 * v 3) +
        2 * ε * s ε * v 2 * v 3 + ε * s ε * v 3 ^ 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
    Hmat, dotProduct, Fin.sum_univ_four]
  ring

/-- The two matching entries of each off-diagonal pair make the matrix Hermitian. -/
private theorem hermitian (ε : ℝ) : (Hmat ε).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Hmat]

/-- The Rayleigh numerator attains a maximum on the Euclidean unit sphere. -/
private theorem exists_rayleigh_max (ε : ℝ) :
    ∃ v : Space, ‖v‖ = 1 ∧
      ∀ w : Space, ‖w‖ = 1 →
        ⟪(Hmat ε).toEuclideanLin w, w⟫ ≤ ⟪(Hmat ε).toEuclideanLin v, v⟫ := by
  let T : Space →L[ℝ] Space := (Hmat ε).toEuclideanLin.toContinuousLinearMap
  have hn : (Metric.sphere (0 : Space) 1).Nonempty :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨v, hv, hmax⟩ := (isCompact_sphere (0 : Space) 1).exists_isMaxOn hn
    T.reApplyInnerSelf_continuous.continuousOn
  exact ⟨v, by simpa using hv, fun w hw => hmax (by simpa using hw)⟩

/-- The Rayleigh maximum is a matrix eigenvalue and dominates every eigenvalue. -/
private theorem rayleigh_max_spectral (ε : ℝ) (v : Space) (hv : ‖v‖ = 1)
    (hmax : ∀ w : Space, ‖w‖ = 1 →
      ⟪(Hmat ε).toEuclideanLin w, w⟫ ≤ ⟪(Hmat ε).toEuclideanLin v, v⟫) :
    IsGreatest (spectrum ℝ (Hmat ε)) ⟪(Hmat ε).toEuclideanLin v, v⟫ := by
  let T : Space →L[ℝ] Space := (Hmat ε).toEuclideanLin.toContinuousLinearMap
  have hsym : ((Hmat ε).toEuclideanLin).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (hermitian ε)
  have hself : IsSelfAdjoint T :=
    (LinearMap.isSelfAdjoint_toContinuousLinearMap_iff _).2
      ((LinearMap.isSymmetric_iff_isSelfAdjoint _).1 hsym)
  have hlocal : IsMaxOn T.reApplyInnerSelf (Metric.sphere 0 ‖v‖) v := by
    intro w hw
    exact hmax w (by simpa [hv] using hw)
  have hne : v ≠ 0 := by
    intro h
    simp [h] at hv
  refine ⟨?_, ?_⟩
  · rw [← Matrix.spectrum_toLpLin 2]
    have he := Module.End.hasEigenvalue_of_hasEigenvector
      (hself.hasEigenvector_of_isLocalExtrOn hne (Or.inr hlocal.isLocalMaxOn))
    simpa [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      hv, T] using he.mem_spectrum
  · rw [(hermitian ε).spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    simpa [Matrix.IsHermitian.eigenvalues_eq, EuclideanSpace.inner_eq_star_dotProduct,
      Matrix.ofLp_toLpLin, dotProduct_comm] using
      hmax ((hermitian ε).eigenvectorBasis i) ((hermitian ε).eigenvectorBasis.norm_eq_one i)

/-- Cauchy–Schwarz combines the first two coordinates into their nonnegative Euclidean length. -/
private theorem rayleigh_le_objective {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (v : Space) :
    ⟪(Hmat ε).toEuclideanLin v, v⟫ ≤
      Feps ε (Real.sqrt (v 0 ^ 2 + v 1 ^ 2)) |v 2| |v 3| := by
  have hs := s_nonneg h1
  have hc := Real.sum_mul_le_sqrt_mul_sqrt
    (s := Finset.univ) (f := ![v 0, v 1]) (g := ![v 2, s ε * v 3])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  rw [mul_pow] at hc
  have hcross : v 2 * v 3 ≤ |v 2| * |v 3| := by
    rw [← abs_mul]
    exact le_abs_self _
  rw [form_coordinates, Feps, sq_abs, sq_abs]
  nlinarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ 2 * s ε by positivity),
    mul_le_mul_of_nonneg_left hcross (show 0 ≤ 2 * ε * s ε by positivity)]

/-- Align the first two coordinates with the vector of amplitudes to realize the objective. -/
private theorem exists_rayleigh_eq_objective {ε x y z : ℝ} (h0 : 0 < ε) (h1 : ε < 1)
    (hunit : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ∃ v : Space, ‖v‖ = 1 ∧ ⟪(Hmat ε).toEuclideanLin v, v⟫ = Feps ε x y z := by
  let d := Real.sqrt (y ^ 2 + (s ε) ^ 2 * z ^ 2)
  have hd : d ^ 2 = y ^ 2 + (s ε) ^ 2 * z ^ 2 := Real.sq_sqrt (by positivity)
  by_cases h : d = 0
  · have hy0 : y = 0 := by rw [h] at hd; nlinarith [sq_nonneg (s ε * z)]
    have hz0 : z = 0 := by
      have hp : s ε * z = 0 := by rw [h, hy0] at hd; nlinarith [sq_nonneg (s ε * z)]
      exact (mul_eq_zero.mp hp).resolve_left (s_pos h0 h1).ne'
    subst y
    subst z
    refine ⟨toLp 2 ![x, 0, 0, 0], ?_, ?_⟩
    · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      simpa [norm_coordinates] using hunit
    · rw [form_coordinates, Feps]
      simp
  · refine ⟨toLp 2 ![x * y / d, x * (s ε * z) / d, y, z], ?_, ?_⟩
    · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [norm_coordinates, one_pow]
      change (x * y / d) ^ 2 + (x * (s ε * z) / d) ^ 2 + y ^ 2 + z ^ 2 = 1
      have hxy : (x * y / d) ^ 2 + (x * (s ε * z) / d) ^ 2 = x ^ 2 := by
        field_simp
        linear_combination -x ^ 2 * hd
      linarith
    · rw [form_coordinates, Feps]
      change 2 * s ε * (x * y / d * y + s ε * (x * (s ε * z) / d) * z) +
        2 * ε * s ε * y * z + ε * s ε * z ^ 2 =
        2 * s ε * x * d + 2 * ε * s ε * y * z + ε * s ε * z ^ 2
      field_simp
      linear_combination -2 * s ε * x * hd

/-- Both variational problems attain the same maximum. -/
private theorem exists_rayleigh_eq_max_f {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    maxF ε ∈ sphereImage ε ∧ ∃ v : Space, ‖v‖ = 1 ∧
      ⟪(Hmat ε).toEuclideanLin v, v⟫ = maxF ε ∧
      ∀ w : Space, ‖w‖ = 1 → ⟪(Hmat ε).toEuclideanLin w, w⟫ ≤ maxF ε := by
  obtain ⟨v, hv, hmax⟩ := exists_rayleigh_max ε
  have hbound : ∀ t ∈ sphereImage ε, t ≤ ⟪(Hmat ε).toEuclideanLin v, v⟫ := by
    rintro _ ⟨⟨x, y, z⟩, ⟨_, _, _, hunit⟩, rfl⟩
    obtain ⟨w, hw, heq⟩ := exists_rayleigh_eq_objective h0 h1 hunit
    exact heq.symm.le.trans (hmax w hw)
  have hmem : Feps ε (Real.sqrt (v 0 ^ 2 + v 1 ^ 2)) |v 2| |v 3| ∈ sphereImage ε := by
    refine ⟨⟨_, _, _⟩, ⟨Real.sqrt_nonneg _, abs_nonneg _, abs_nonneg _, ?_⟩, rfl⟩
    have hv' := norm_coordinates v
    rw [hv, one_pow] at hv'
    change (Real.sqrt (v 0 ^ 2 + v 1 ^ 2)) ^ 2 + |v 2| ^ 2 + |v 3| ^ 2 = 1
    rw [Real.sq_sqrt (show 0 ≤ v 0 ^ 2 + v 1 ^ 2 by positivity), sq_abs, sq_abs]
    linarith
  have heq : maxF ε = ⟪(Hmat ε).toEuclideanLin v, v⟫ :=
    le_antisymm (csSup_le ⟨_, hmem⟩ hbound)
      ((rayleigh_le_objective h0.le h1.le v).trans (le_csSup ⟨_, hbound⟩ hmem))
  refine ⟨?_, v, hv, heq.symm, fun w hw => (hmax w hw).trans_eq heq.symm⟩
  have hl := le_csSup (show BddAbove (sphereImage ε) from ⟨_, hbound⟩) hmem
  have hatt : Feps ε (Real.sqrt (v 0 ^ 2 + v 1 ^ 2)) |v 2| |v 3| = maxF ε :=
    le_antisymm hl (heq.trans_le (rayleigh_le_objective h0.le h1.le v))
  rwa [← hatt]

/-- For every interior damping parameter, the maximum in the fixed-order variational
problem is the largest real eigenvalue of the paper's matrix (Corollary 4.2). -/
public theorem max_f_is_greatest_spectrum {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    IsGreatest (spectrum ℝ (Hmat ε)) (maxF ε) := by
  obtain ⟨_, v, hv, heq, hmax⟩ := exists_rayleigh_eq_max_f h0 h1
  rw [← heq]
  exact rayleigh_max_spectral ε v hv (fun w hw => (hmax w hw).trans_eq heq.symm)

/-- The determinant of the characteristic matrix is the quartic in Corollary 4.2. -/
public theorem det_amplitude_damping_charmatrix (ε μ : ℝ) :
    (Matrix.scalar (Fin 4) μ - Hmat ε).det = pEps ε μ := by
  rw [Matrix.det_succ_row_zero]
  have hindex : (2 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero,
    Hmat, Matrix.scalar_apply, Matrix.diagonal_apply, pEps, hindex]
  ring

/-- The fixed-order variational maximum is the largest real root of the quartic. -/
public theorem max_f_is_greatest_quartic_root {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    IsGreatest {μ : ℝ | pEps ε μ = 0} (maxF ε) := by
  convert max_f_is_greatest_spectrum h0 h1 using 1
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly,
    det_amplitude_damping_charmatrix]
  rfl

/-- The variational optimum strictly exceeds the survival amplitude for all interior
damping parameters, as required in Lemma E.2. The Rayleigh witness uses the first,
third, and fourth coordinates in the ratio one to one to the damping parameter. -/
public theorem survival_lt_max_f {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    s ε < maxF ε := by
  obtain ⟨_, _, _, _, hmax⟩ := exists_rayleigh_eq_max_f h0 h1
  let d := Real.sqrt (2 + ε ^ 2)
  have hd : d ^ 2 = 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hdpos : 0 < d := Real.sqrt_pos.2 (by positivity)
  let w : Space := toLp 2 ![1 / d, 0, 1 / d, ε / d]
  have hw : ‖w‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_coordinates]
    change (1 / d) ^ 2 + 0 ^ 2 + (1 / d) ^ 2 + (ε / d) ^ 2 = 1 ^ 2
    field_simp [hdpos.ne']
    linear_combination -hd
  apply lt_of_lt_of_le _ (hmax w hw)
  rw [form_coordinates]
  change s ε < 2 * s ε * (1 / d * (1 / d) + s ε * 0 * (ε / d)) +
    2 * ε * s ε * (1 / d) * (ε / d) + ε * s ε * (ε / d) ^ 2
  field_simp [hdpos.ne']
  nlinarith only [congrArg (s ε * ·) hd, mul_pos (s_pos h0 h1) (sq_pos_of_pos h0),
    mul_pos (s_pos h0 h1) (pow_pos h0 3)]

/-- The fixed-order variational maximum is strictly below the general-process
closed coherence value for every interior damping parameter (Lemma 4.5).
The gap follows by completing squares at an attained maximum. -/
public theorem max_f_lt_general_process_coherence {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    maxF ε < muGenClosed ε := by
  obtain ⟨⟨x, y, z⟩, ⟨_, _, _, hunit⟩, heq⟩ := (exists_rayleigh_eq_max_f h0 h1).1
  change Feps ε x y z = maxF ε at heq
  rw [← heq]
  let m := muGenClosed ε
  let d := Real.sqrt (y ^ 2 + (s ε) ^ 2 * z ^ 2)
  have hs := s_pos h0 h1
  have hs2 := s_sq h1.le
  have hR := R_sq_eq h0 h1
  have hRpos := R_pos h0 h1
  have hRlt : 1 - ε < Rε ε := by
    apply (sq_lt_sq₀ (by linarith) hRpos.le).mp
    nlinarith only [hR, hs2, h0]
  have hms : s ε < m := by
    unfold m muGenClosed
    simpa using mul_lt_mul_of_pos_left (show 1 < ε + Rε ε by linarith) hs
  have hm : 0 < m := hs.trans hms
  have hm2 : m ^ 2 = (s ε) ^ 4 + 2 * ε * s ε * m := by
    unfold m muGenClosed
    linear_combination (s ε) ^ 2 * hR
  have hd : d ^ 2 = y ^ 2 + (s ε) ^ 2 * z ^ 2 := Real.sq_sqrt (by positivity)
  have hgap : m * (m - Feps ε x y z) =
      (m * x - s ε * d) ^ 2 + ε * s ε * m * (y - z) ^ 2 +
        ε * s ε * (m - s ε) * y ^ 2 := by
    change m * (m - (2 * s ε * x * d + 2 * ε * s ε * y * z + ε * s ε * z ^ 2)) =
      (m * x - s ε * d) ^ 2 + ε * s ε * m * (y - z) ^ 2 +
        ε * s ε * (m - s ε) * y ^ 2
    linear_combination -(m ^ 2) * hunit + (y ^ 2 + z ^ 2) * hm2 - (s ε) ^ 2 * hd +
      (s ε) ^ 2 * y ^ 2 * hs2
  have hpos : 0 < m * (m - Feps ε x y z) := by
    rw [hgap]
    have ha : 0 < ε * s ε * m := by positivity
    have hb : 0 < ε * s ε * (m - s ε) := by positivity
    by_cases hy : y = 0
    · by_cases hz : z = 0
      · have hx : x ≠ 0 := by intro hx; simp [hx, hy, hz] at hunit
        simp [hy, hz, d, sq_pos_of_ne_zero (mul_ne_zero hm.ne' hx)]
      · have hdiff : y - z ≠ 0 := by simpa [hy] using hz
        exact add_pos_of_pos_of_nonneg
          (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos ha (sq_pos_of_ne_zero hdiff)))
          (mul_nonneg hb.le (sq_nonneg _))
    · exact add_pos_of_nonneg_of_pos
        (add_nonneg (sq_nonneg _) (mul_nonneg ha.le (sq_nonneg _)))
        (mul_pos hb (sq_pos_of_ne_zero hy))
  exact sub_pos.mp (pos_of_mul_pos_right hpos hm.le)

end Qatlib.Papers.CausalHier26.MiscHierarchy.FixedOrder
