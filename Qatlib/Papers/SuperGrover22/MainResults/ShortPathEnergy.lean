/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short-path variational bounds

The short-path compression in [DalzellEtAl2023SuperGrover], Propositions 5 and 6,
is the quadratic form of a symmetric Hamiltonian on the orthogonal complement of the
reference state. We use actual continuous linear operators and the Hilbert-space norm.
The non-strict compression assumption gives a non-strict excited-energy bound.
The ground-energy estimate uses a Euclidean squared-norm bound on the perturbation
applied to the uniform state, obtained from the support of a diagonal potential.

See [arXiv:2212.01513v2](https://arxiv.org/abs/2212.01513v2), Appendix A.1.1 and A.1.4.
The compression bound is an input here.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace Qatlib.Papers.SuperGrover22.MainResults

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The short-path compression bounds the Hamiltonian on the orthogonal complement
of any unit eigenvector below the compression threshold. This also excludes a second
independent ground eigenvector at that energy. -/
theorem short_path_excited_energy (K : E →L[ℝ] E) (u g : E) (e c : ℝ)
    (hg : ‖g‖ = 1) (he : e < c) (hKg : K g = e • g)
    (hK : K.toLinearMap.IsSymmetric)
    (hshort : ∀ w, ⟪u, w⟫_ℝ = 0 → c * ‖w‖ ^ 2 ≤ ⟪w, K w⟫_ℝ)
    (v : E) (hv : ⟪g, v⟫_ℝ = 0) :
    c * ‖v‖ ^ 2 ≤ ⟪v, K v⟫_ℝ := by
  have hgu : ⟪u, g⟫_ℝ ≠ 0 := by
    intro h
    have hs := hshort g h
    rw [hKg, real_inner_smul_right, real_inner_self_eq_norm_sq, hg] at hs
    nlinarith
  let a := -⟪u, v⟫_ℝ / ⟪u, g⟫_ℝ
  have ha : ⟪u, v + a • g⟫_ℝ = 0 := by
    rw [inner_add_right, real_inner_smul_right]
    simp [a, hgu]
  have hvg : ⟪v, g⟫_ℝ = 0 := by rw [real_inner_comm, hv]
  have hcross : ⟪g, K v⟫_ℝ = 0 := by
    rw [← hK.apply_clm g v, hKg, real_inner_smul_left, hv, mul_zero]
  have hs := hshort _ ha
  have hn : ‖v + a • g‖ ^ 2 = ‖v‖ ^ 2 + a ^ 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ)
      v (a • g) (by simp [real_inner_smul_right, hvg])
    simpa only [← sq, norm_smul, Real.norm_eq_abs, hg, mul_one, sq_abs] using h
  rw [hn, map_add, map_smul, hKg] at hs
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hcross, hvg, mul_zero, zero_add, add_zero, real_inner_self_eq_norm_sq, hg, one_pow,
    mul_one] at hs
  nlinarith [mul_nonneg (sub_nonneg.mpr he.le) (sq_nonneg a)]

/-- A short-path gap of size `d` above `-1` gives a lower bound on every unit vector's
energy. The leading correction uses the first moment of the perturbation at the
reference state and the second correction uses its squared Hilbert-space norm. -/
theorem short_path_energy_lower_bound (A V : E →L[ℝ] E) (u : E) (b d p : ℝ)
    (hu : ‖u‖ = 1) (hAu : A u = -u)
    (hK : (A - b • V).toLinearMap.IsSymmetric)
    (hb : 0 ≤ b) (hd : 0 < d) (hp : 0 ≤ p)
    (hmoment : ⟪u, V u⟫_ℝ ≤ p) (hnorm : ‖V u‖ ^ 2 ≤ p)
    (hshort : ∀ w, ⟪u, w⟫_ℝ = 0 →
      (-1 + d) * ‖w‖ ^ 2 ≤ ⟪w, (A - b • V) w⟫_ℝ)
    (x : E) (hx : ‖x‖ = 1) :
    -1 - p * (b + b ^ 2 / d) ≤ ⟪x, (A - b • V) x⟫_ℝ := by
  let K := A - b • V
  let a := ⟪u, x⟫_ℝ
  let w := x - a • u
  have hux : ⟪u, w⟫_ℝ = 0 := by
    simp [w, a, inner_sub_right, real_inner_smul_right, hu]
  have hwu : ⟪w, u⟫_ℝ = 0 := by rw [real_inner_comm, hux]
  have hsplit : a • u + w = x := by dsimp only [w]; abel
  have hunit : a ^ 2 + ‖w‖ ^ 2 = 1 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ)
      (a • u) w (by simp [real_inner_smul_left, hux])
    simpa only [← sq, hsplit, hx, one_pow, norm_smul, Real.norm_eq_abs, hu, mul_one,
      sq_abs] using h.symm
  have hsym : ⟪K u, w⟫_ℝ = ⟪u, K w⟫_ℝ := hK.apply_clm u w
  have hcross : ⟪u, K w⟫_ℝ = -b * ⟪w, V u⟫_ℝ := by
    rw [← hsym, real_inner_comm w (K u)]
    simp [K, hAu, inner_sub_right, real_inner_smul_right, hwu]
  have huu : ⟪u, K u⟫_ℝ = -1 - b * ⟪u, V u⟫_ℝ := by
    simp [K, hAu, inner_sub_right, real_inner_smul_right, hu]
  have hexpand : ⟪x, K x⟫_ℝ =
      a ^ 2 * (-1 - b * ⟪u, V u⟫_ℝ) - 2 * a * b * ⟪w, V u⟫_ℝ + ⟪w, K w⟫_ℝ := by
    conv_lhs => rw [← hsplit]
    rw [map_add, map_smul]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm (K u) w, hsym, hcross, huu]
    ring
  have hcs : a * ⟪w, V u⟫_ℝ ≤ |a| * ‖w‖ * ‖V u‖ := by
    calc
      _ ≤ |a * ⟪w, V u⟫_ℝ| := le_abs_self _
      _ ≤ _ := by
        rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
  have hyoung : 2 * a * b * ⟪w, V u⟫_ℝ ≤
      d * ‖w‖ ^ 2 + a ^ 2 * (b ^ 2 / d) * ‖V u‖ ^ 2 := by
    have h := mul_nonneg (inv_nonneg.mpr hd.le)
      (sq_nonneg (d * ‖w‖ - b * |a| * ‖V u‖))
    have h' := mul_le_mul_of_nonneg_left hcs (show 0 ≤ 2 * b by positivity)
    have hidentity : d⁻¹ * (d * ‖w‖ - b * |a| * ‖V u‖) ^ 2 =
        d * ‖w‖ ^ 2 + a ^ 2 * (b ^ 2 / d) * ‖V u‖ ^ 2 -
          2 * b * (|a| * ‖w‖ * ‖V u‖) := by
      simp only [sub_sq, mul_pow, sq_abs]
      field_simp
      ring
    rw [hidentity] at h
    linarith only [h, h']
  have hdiag := mul_le_mul_of_nonneg_left hmoment (show 0 ≤ a ^ 2 * b by positivity)
  have hpert := mul_le_mul_of_nonneg_left hnorm
    (show 0 ≤ a ^ 2 * (b ^ 2 / d) by positivity)
  have hscale := mul_le_mul_of_nonneg_right
    (show a ^ 2 ≤ 1 by nlinarith [sq_nonneg ‖w‖])
    (show 0 ≤ p * (b + b ^ 2 / d) by positivity)
  change -1 - p * (b + b ^ 2 / d) ≤ ⟪x, K x⟫_ℝ
  rw [hexpand]
  have hw := hshort w hux
  change (-1 + d) * ‖w‖ ^ 2 ≤ ⟪w, K w⟫_ℝ at hw
  linarith only [hunit, hdiag, hpert, hscale, hyoung, hw]

/-- For a diagonal potential in `[0,1]` supported on a fraction at most `p` of the
computational basis, a uniform reference state gives both perturbation moments
needed by the short-path ground-energy bound. -/
theorem short_path_uniform_energy_lower_bound {ι : Type*} [Fintype ι]
    (A V : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (u : EuclideanSpace ℝ ι) (s : Finset ι) (f : ι → ℝ) (b d p : ℝ)
    (hu : ‖u‖ = 1) (hflat : ∀ i, u i ^ 2 = (Fintype.card ι : ℝ)⁻¹)
    (hAu : A u = -u) (hK : (A - b • V).toLinearMap.IsSymmetric)
    (hdiag : ∀ x i, V x i = f i * x i)
    (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) (hs : ∀ i ∉ s, f i = 0)
    (hb : 0 ≤ b) (hd : 0 < d) (hp : 0 ≤ p)
    (htail : (s.card : ℝ) / Fintype.card ι ≤ p)
    (hshort : ∀ w, ⟪u, w⟫_ℝ = 0 →
      (-1 + d) * ‖w‖ ^ 2 ≤ ⟪w, (A - b • V) w⟫_ℝ)
    (x : EuclideanSpace ℝ ι) (hx : ‖x‖ = 1) :
    -1 - p * (b + b ^ 2 / d) ≤ ⟪x, (A - b • V) x⟫_ℝ := by
  classical
  have hmass (g : ι → ℝ) (hg : ∀ i, g i ≤ 1) (hgs : ∀ i ∉ s, g i = 0) :
      (∑ i, g i * u i ^ 2) ≤ p := by
    calc
      _ = ∑ i ∈ s, g i * u i ^ 2 := by
        symm
        apply Finset.sum_subset (Finset.subset_univ s)
        intro i _ hi
        simp [hgs i hi]
      _ ≤ ∑ _i ∈ s, (Fintype.card ι : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro i _
        rw [hflat]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hg i)
          (show 0 ≤ (Fintype.card ι : ℝ)⁻¹ by positivity)
      _ ≤ p := by simpa [div_eq_mul_inv] using htail
  apply short_path_energy_lower_bound A V u b d p hu hAu hK hb hd hp _ _ hshort x hx
  · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    change (∑ i, V u i * u i) ≤ p
    simpa only [hdiag, mul_assoc, sq] using
      hmass f (fun i => (hf i).2) hs
  · rw [EuclideanSpace.real_norm_sq_eq]
    have hf2 (i : ι) : f i ^ 2 ≤ 1 := calc
      f i ^ 2 ≤ f i * 1 := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (hf i).2 (hf i).1
      _ ≤ 1 := by simpa using (hf i).2
    simpa only [hdiag, mul_pow] using
      hmass (fun i => f i ^ 2) hf2 (fun i hi => by simp [hs i hi])

/-- The numerical step of Lemma 5. With short-path gap `1/n`, a potential of strength
at most one and support fraction at most `1/(2n⁴)` give a ground-energy shift of at
most `1/n³`. The upper bound is the variational bound at the reference state. -/
theorem small_ground_energy_shift_of_short_path {ι : Type*} [Fintype ι]
    (A V : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (u g : EuclideanSpace ℝ ι) (s : Finset ι) (f : ι → ℝ) (b e : ℝ)
    (n : ℕ) (hn : 0 < n)
    (hu : ‖u‖ = 1) (hflat : ∀ i, u i ^ 2 = (Fintype.card ι : ℝ)⁻¹)
    (hAu : A u = -u) (hK : (A - b • V).toLinearMap.IsSymmetric)
    (hdiag : ∀ x i, V x i = f i * x i)
    (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) (hs : ∀ i ∉ s, f i = 0)
    (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (htail : (s.card : ℝ) / Fintype.card ι ≤ 1 / (2 * (n : ℝ) ^ 4))
    (hshort : ∀ w, ⟪u, w⟫_ℝ = 0 →
      (-1 + 1 / (n : ℝ)) * ‖w‖ ^ 2 ≤ ⟪w, (A - b • V) w⟫_ℝ)
    (hg : ‖g‖ = 1) (hge : (A - b • V) g = e • g)
    (hmin : ∀ x, ‖x‖ = 1 → e ≤ ⟪x, (A - b • V) x⟫_ℝ) :
    -1 - 1 / (n : ℝ) ^ 3 ≤ e ∧ e ≤ -1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by positivity
  have hlow := short_path_uniform_energy_lower_bound A V u s f b (1 / (n : ℝ))
    (1 / (2 * (n : ℝ) ^ 4)) hu hflat hAu hK hdiag hf hs hb
    (by positivity) (by positivity) htail hshort g hg
  rw [hge, real_inner_smul_right, real_inner_self_eq_norm_sq, hg, one_pow, mul_one] at hlow
  have hscalar : (1 / (2 * (n : ℝ) ^ 4)) * (b + b ^ 2 / (1 / (n : ℝ))) ≤
      1 / (n : ℝ) ^ 3 := by
    have hinv : ((1 : ℝ) / n)⁻¹ = n := by simp
    rw [div_eq_mul_inv (b ^ 2), hinv]
    have hb2 : b ^ 2 ≤ 1 := by nlinarith [mul_nonneg hb (sub_nonneg.mpr hb1)]
    have hprod := mul_le_mul_of_nonneg_right hb2 hnp.le
    calc
      _ ≤ (1 / (2 * (n : ℝ) ^ 4)) * (2 * n) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by field_simp [hnp.ne']
  have hmoment : 0 ≤ ⟪u, V u⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    change 0 ≤ ∑ i, V u i * u i
    apply Finset.sum_nonneg
    intro i _
    rw [hdiag, mul_assoc, ← sq]
    exact mul_nonneg (hf i).1 (sq_nonneg _)
  have hupper := hmin u hu
  simp only [sub_apply, smul_apply, hAu,
    inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hu, one_pow] at hupper
  exact ⟨by linarith, by linarith [mul_nonneg hb hmoment]⟩

end Qatlib.Papers.SuperGrover22.MainResults
