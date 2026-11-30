/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

/-!
# Orthogonal training constraints and their Gaussian mass

[WiebeKapoorSvore2016], Theorem 2 in the [NeurIPS paper](https://proceedings.neurips.cc/paper/2016/hash/d47268e9db2e9aa3827bba3afb7ff94a-Abstract.html)
uses the mass of the version space, which requires every signed score to be positive. For
orthogonal samples, each training coordinate contributes a factor of one half to the
joint Gaussian probability. The same event has equal probability under the spherical law
obtained by taking the direction of a standard Gaussian.

The finite pool calculation uses independent candidates. Its plug-in comparison uses the
margin-based probability in the [UAI 2022 supplement](https://proceedings.mlr.press/v180/roget22a/roget22a-supp.pdf#page=2)
at the full training dimension of two hundred.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace Qatlib.Papers.QPerceptron16

/-- The signed score for a feature equal to its basis vector times its label is the
corresponding coordinate of the weight. Labels are real signs, so this also permits
training sets containing both classes. -/
theorem signed_basis_score {D : ℕ} (w : Fin D → ℝ) (i : Fin D) (label : ℝ)
    (hlabel : label ^ 2 = 1) : label * (w ⬝ᵥ Pi.single i label) = w i := by
  rw [dotProduct_single]
  calc
    _ = w i * label ^ 2 := by ring
    _ = w i := by rw [hlabel, mul_one]

/-- A weight lies in the version space when all training coordinates are strictly positive. -/
def basisCone {D : ℕ} (S : Finset (Fin D)) : Set (Fin D → ℝ) :=
  {w | ∀ i ∈ S, 0 < w i}

/-- The standard isotropic Gaussian in orthonormal coordinates. -/
noncomputable def coordinateGaussian (D : ℕ) : Measure (Fin D → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

private instance (D : ℕ) : IsProbabilityMeasure (coordinateGaussian D) := by
  unfold coordinateGaussian
  infer_instance

/-- The coordinate product is the Euclidean standard Gaussian in the standard basis. -/
theorem coordinate_gaussian_eq_std_gaussian (D : ℕ) :
    (coordinateGaussian D).map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ (Fin D)) :=
  map_pi_eq_stdGaussian

/-- A nonempty subset of basis constraints has maximum unit margin `1 / √|S|`.
The unit weight attaining it has zero coordinates outside the training subset. -/
theorem basis_subset_max_unit_margin {D : ℕ} (S : Finset (Fin D)) (hS : S.Nonempty) :
    IsGreatest {γ : ℝ | ∃ w : Fin D → ℝ, (∑ i, w i ^ 2) = 1 ∧ ∀ i ∈ S, γ ≤ w i}
      (1 / Real.sqrt (S.card : ℝ)) := by
  have hm : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have ht := Real.sqrt_pos.mpr hm
  have ht2 := Real.sq_sqrt hm.le
  constructor
  · let w : Fin D → ℝ := fun i => if i ∈ S then 1 / Real.sqrt (S.card : ℝ) else 0
    refine ⟨w, ?_, fun i hi => by simp [w, hi]⟩
    simp only [w, apply_ite (fun x : ℝ => x ^ 2), zero_pow (by decide : 2 ≠ 0)]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      div_pow, one_pow, ht2, mul_one_div, div_self hm.ne']
  · rintro γ ⟨w, hw, hγ⟩
    by_cases h : 0 ≤ γ
    · have hsum : (S.card : ℝ) * γ ^ 2 ≤ 1 := calc
        _ = ∑ _i ∈ S, γ ^ 2 := by simp
        _ ≤ ∑ i ∈ S, w i ^ 2 := Finset.sum_le_sum fun i hi =>
          pow_le_pow_left₀ h (hγ i hi) 2
        _ ≤ ∑ i, w i ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) fun i _ _ => sq_nonneg (w i)
        _ = 1 := hw
      apply (le_div_iff₀ ht).2
      apply (sq_le_sq₀ (mul_nonneg h ht.le) zero_le_one).1
      rw [mul_pow, ht2, mul_comm]
      simpa using hsum
    · exact (le_of_not_ge h).trans (by positivity)

/-- For all `D` basis constraints the largest unit margin is `1 / √D`. -/
theorem basis_max_unit_margin {D : ℕ} (hD : 0 < D) :
    IsGreatest {γ : ℝ | ∃ w : Fin D → ℝ, (∑ i, w i ^ 2) = 1 ∧ ∀ i, γ ≤ w i}
      (1 / Real.sqrt (D : ℝ)) := by
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  simpa using basis_subset_max_unit_margin (Finset.univ : Finset (Fin D)) Finset.univ_nonempty

/-- A standard Gaussian coordinate has no atom at any real point. -/
private theorem gaussian_singleton_zero (x : ℝ) : (gaussianReal 0 1) {x} = 0 :=
  gaussianReal_absolutelyContinuous 0 one_ne_zero (by simp)

/-- Symmetry and absence of an atom at zero give half the Gaussian mass to positive scores. -/
private theorem gaussian_pos_half : (gaussianReal 0 1) (Ioi 0) = (1 / 2 : ℝ≥0∞) := by
  have hs : (gaussianReal 0 1) (Ioi 0) = (gaussianReal 0 1) (Iio 0) := by
    calc
      _ = ((gaussianReal 0 1).map (fun x => -x)) (Ioi 0) := by rw [gaussianReal_map_neg, neg_zero]
      _ = _ := by
        rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
        congr 1
        ext x
        simp
  have hsplit : (gaussianReal 0 1) (Ioi 0) + (gaussianReal 0 1) (Ioi 0) = 1 := by
    nth_rw 2 [hs]
    rw [← measure_union Ioi_disjoint_Iio_same measurableSet_Iio, union_comm, Iio_union_Ioi,
      measure_compl (measurableSet_singleton _) (measure_ne_top _ _), gaussian_singleton_zero,
      measure_univ, tsub_zero]
  rw [← two_mul] at hsplit
  calc
    _ = (1 / 2 : ℝ≥0∞) * (2 * (gaussianReal 0 1) (Ioi 0)) := by
      rw [← mul_assoc, div_eq_mul_inv, one_mul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
        one_mul]
    _ = _ := by rw [hsplit, mul_one]

/-- The cone is a measurable rectangle with unrestricted coordinates outside the training set. -/
private theorem basis_cone_eq_pi {D : ℕ} (S : Finset (Fin D)) :
    basisCone S = univ.pi (fun i => if i ∈ S then Ioi (0 : ℝ) else univ) := by
  ext w
  simp only [basisCone, mem_ofPred_eq, mem_univ_pi]
  constructor
  · intro hw i
    by_cases hi : i ∈ S
    · simpa [hi] using hw i hi
    · simp [hi]
  · intro hw i hi
    simpa [hi] using hw i

/-- The product Gaussian law gives a factor of one half for each constrained coordinate. -/
theorem gaussian_basis_cone_mass {D : ℕ} (S : Finset (Fin D)) :
    coordinateGaussian D (basisCone S) = (1 / 2 : ℝ≥0∞) ^ S.card := by
  rw [basis_cone_eq_pi, coordinateGaussian, Measure.pi_pi]
  simp only [apply_ite (gaussianReal 0 1), gaussian_pos_half, measure_univ,
    Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- A draw that must pass every basis constraint succeeds with probability `2⁻ᴰ`. -/
theorem gaussian_full_basis_cone_mass (D : ℕ) :
    (coordinateGaussian D).real (basisCone Finset.univ) = (1 / 2 : ℝ) ^ D := by
  simp [measureReal_def, gaussian_basis_cone_mass, ENNReal.toReal_pow]

/-- The full-basis success probability decays exponentially to zero with dimension. -/
theorem gaussian_full_basis_mass_tendsto_zero :
    Tendsto (fun D => (coordinateGaussian D).real (basisCone Finset.univ)) atTop (𝓝 0) := by
  simpa only [gaussian_full_basis_cone_mass] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)

/-- The ratio of the Gaussian mass to the full-basis margin tends to zero, ruling out
a positive dimension-independent lower bound proportional to the margin. -/
theorem gaussian_full_basis_mass_div_margin_tendsto_zero :
    Tendsto (fun D => (coordinateGaussian D).real (basisCone Finset.univ) /
      (1 / Real.sqrt (D : ℝ))) atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 1
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  apply squeeze_zero' (by filter_upwards with D; positivity) _ h
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with D hD
  have hd : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hs : Real.sqrt (D : ℝ) ≤ (D : ℝ) :=
    (Real.sqrt_le_sqrt (le_self_pow₀ hd (by decide : 2 ≠ 0))).trans_eq
      (Real.sqrt_sq (by positivity))
  simpa only [gaussian_full_basis_cone_mass, div_div_eq_mul_div, div_one, pow_one, mul_comm] using
    mul_le_mul_of_nonneg_left hs (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) D)

/-- Euclidean radial normalization in orthonormal coordinates. At the zero vector it returns zero. -/
noncomputable def basisDirection {D : ℕ} (w : Fin D → ℝ) : Fin D → ℝ :=
  fun i => w i / Real.sqrt (∑ j, w j ^ 2)

/-- The spherical draw is obtained by taking the direction of a standard Gaussian draw. -/
noncomputable def sphericalWeights (D : ℕ) : Measure (Fin D → ℝ) :=
  (coordinateGaussian D).map basisDirection

/-- Radial normalization has unit Euclidean length away from the zero vector. -/
private theorem basis_direction_unit {D : ℕ} {w : Fin D → ℝ} (hw : w ≠ 0) :
    ∑ i, basisDirection w i ^ 2 = 1 := by
  have hsum : 0 < ∑ i, w i ^ 2 := by
    apply lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg (w i))
    intro h
    apply hw
    funext i
    have hi := Finset.single_le_sum (f := fun j => w j ^ 2)
      (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)
    change w i = 0
    nlinarith only [hi, h]
  simp only [basisDirection, div_pow, Real.sq_sqrt hsum.le]
  rw [← Finset.sum_div, div_self hsum.ne']

/-- In positive dimension a spherical draw has unit Euclidean length almost surely. -/
theorem spherical_weights_unit_ae {D : ℕ} (hD : 0 < D) :
    ∀ᵐ w ∂sphericalWeights D, (∑ i, w i ^ 2) = 1 := by
  have hm : Measurable (basisDirection (D := D)) := by unfold basisDirection; fun_prop
  rw [sphericalWeights, ae_map_iff hm.aemeasurable]
  · filter_upwards [ae_iff.mpr (show coordinateGaussian D {w | ¬ w ≠ 0} = 0 by
      simp [coordinateGaussian, Measure.pi_singleton, gaussian_singleton_zero, hD.ne'])] with w hw
    exact basis_direction_unit hw
  · exact measurableSet_eq_fun (by fun_prop) measurable_const

/-- Taking the direction preserves the joint training event and its exact Gaussian mass. -/
theorem spherical_basis_cone_mass {D : ℕ} (S : Finset (Fin D)) :
    sphericalWeights D (basisCone S) = (1 / 2 : ℝ≥0∞) ^ S.card := by
  have hm : Measurable (basisDirection (D := D)) := by unfold basisDirection; fun_prop
  have hs : MeasurableSet (basisCone S) := by
    rw [basis_cone_eq_pi]
    exact MeasurableSet.univ_pi fun i => by split <;> simp
  rw [sphericalWeights, Measure.map_apply hm hs, ← gaussian_basis_cone_mass S]
  congr 1
  ext w
  change (∀ i ∈ S, 0 < w i / Real.sqrt (∑ j, w j ^ 2)) ↔ ∀ i ∈ S, 0 < w i
  constructor
  · intro h i hi
    by_contra! hn
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hn (Real.sqrt_nonneg _))) (h i hi)
  · intro h i hi
    apply div_pos (h i hi)
    exact Real.sqrt_pos.mpr ((sq_pos_of_pos (h i hi)).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)))

/-- In a pool of independent Gaussian candidates, a training-consistent candidate
appears with probability one minus the product of the individual miss probabilities. -/
theorem gaussian_pool_hit_probability (D K : ℕ) :
    (Measure.pi fun _ : Fin K => coordinateGaussian D).real
      {ws | ∃ j, ws j ∈ basisCone Finset.univ} = 1 - (1 - (1 / 2 : ℝ)^D)^K := by
  let C := basisCone (Finset.univ : Finset (Fin D))
  have hC : MeasurableSet C := by
    change MeasurableSet (basisCone (Finset.univ : Finset (Fin D)))
    rw [basis_cone_eq_pi]
    exact MeasurableSet.univ_pi fun i => by simp
  have hset : {ws : Fin K → Fin D → ℝ | ∃ j, ws j ∈ C} =
      (univ.pi fun _ : Fin K => Cᶜ)ᶜ := by
    ext ws
    simp
  rw [hset, measureReal_compl (MeasurableSet.univ_pi fun _ => hC.compl)]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one,
    Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  change 1 - ((coordinateGaussian D).real Cᶜ)^K = _
  rw [measureReal_compl hC]
  simp [C, gaussian_full_basis_cone_mass]

/-- For the full two-hundred-coordinate instance with ninety-two independent draws,
the true pool success is at most `92 / 2^200 < 10⁻⁵⁰`. The plug-in prediction based on
the one-coordinate band coefficient and the full-basis margin exceeds `199/200`. -/
theorem orthogonal_pool_budget_separation :
    (Measure.pi fun _ : Fin 92 => coordinateGaussian 200).real
      {ws | ∃ j, ws j ∈ basisCone Finset.univ} ≤ 92 / (2 : ℝ)^200 ∧
    92 / (2 : ℝ)^200 < 1 / (10 : ℝ)^50 ∧
    (199 / 200 : ℝ) < 1 - (1 - Real.sqrt (2 / Real.pi) * (1 / Real.sqrt 200))^92 := by
  refine ⟨?_, by norm_num, ?_⟩
  · rw [gaussian_pool_hit_probability]
    have hp : (1 / 2 : ℝ)^200 ≤ 1 := by norm_num
    have hb := one_add_mul_sub_le_pow (a := 1 - (1 / 2 : ℝ)^200)
      (by linarith : -1 ≤ 1 - (1 / 2 : ℝ)^200) 92
    push_cast at hb
    rw [div_pow, one_pow] at hb ⊢
    linarith
  · have hp := Real.pi_pos
    have hr : (7 / 125 : ℝ) < Real.sqrt (2 / Real.pi) * (1 / Real.sqrt 200) := by
      rw [mul_one_div]
      apply (lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).2
      apply Real.lt_sqrt_of_sq_lt
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      apply (lt_div_iff₀ hp).2
      nlinarith only [Real.pi_lt_d2]
    have hle : Real.sqrt (2 / Real.pi) * (1 / Real.sqrt 200) ≤ 1 := by
      rw [mul_one_div, div_le_one (Real.sqrt_pos.mpr (by norm_num))]
      apply Real.sqrt_le_sqrt
      apply (div_le_iff₀ hp).2
      linarith only [Real.pi_gt_three]
    have hpow := pow_lt_pow_left₀ (show 1 - Real.sqrt (2 / Real.pi) *
        (1 / Real.sqrt 200) < 118 / 125 by linarith) (sub_nonneg.mpr hle) (by decide : 92 ≠ 0)
    have hnum : (199 / 200 : ℝ) < 1 - (118 / 125 : ℝ)^92 := by norm_num
    linarith

end Qatlib.Papers.QPerceptron16
