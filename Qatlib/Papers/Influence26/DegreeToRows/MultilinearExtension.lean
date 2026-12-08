/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Qatlib.Papers.Influence26.InfluenceBound.Bridge.Fourier
public import Qatlib.Papers.Influence26.InfluenceBound.Row.Extension

/-!
# The unique multilinear extension as an expectation of independent signs

[Turturean2026], §6.2, Lemma 6.2. Squarefree real polynomials are represented by their
coefficient on every coordinate subset. The finite product law is defined on the actual
sign cube, and the expectation identity applies to arbitrary real vertex data.
-/

@[expose] public section

namespace Qatlib.Papers.Influence26.InfluenceBound.Extension

open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Evaluate the squarefree polynomial with subset coefficients `c` at a real point. -/
noncomputable def evaluate (c : Finset ι → ℝ) (u : ι → ℝ) : ℝ :=
  ∑ S, c S * ∏ i ∈ S, u i

/-- A squarefree polynomial function on the real space agreeing with the prescribed vertex data. -/
def IsExtension (h : Cube ι → ℝ) (F : (ι → ℝ) → ℝ) : Prop :=
  (∃ c : Finset ι → ℝ, ∀ u, F u = evaluate c u) ∧
  (∀ z : Cube ι, F (fun i => Row.sgn (z i)) = h z)

/-- Extend the cube data by evaluating its Fourier coefficients on all real inputs. -/
noncomputable def interpolate (h : Cube ι → ℝ) : (ι → ℝ) → ℝ :=
  evaluate (Bridge.fourier h)

/-- The Fourier extension is squarefree and has the given vertex data. -/
theorem interpolates (h : Cube ι → ℝ) : IsExtension h (interpolate h) := by
  refine ⟨⟨Bridge.fourier h, fun _ => rfl⟩, fun z => ?_⟩
  exact Bridge.fourier_inversion h z

/-- Cube values fix a multilinear polynomial function uniquely on the entire real space. -/
theorem unique_extension (h : Cube ι → ℝ) : ∃! F, IsExtension h F := by
  refine ⟨interpolate h, interpolates h, ?_⟩
  rintro F ⟨⟨c, hc⟩, hz⟩
  have hv (z : Cube ι) : h z = ∑ S, c S * chi S z :=
    (hz z).symm.trans (hc (fun i => Row.sgn (z i)))
  have he : c = Bridge.fourier h := funext (Bridge.fourier_unique hv)
  funext u
  simp only [hc, he, interpolate]

/-- The product probability mass function chooses independent signs with the prescribed means. -/
noncomputable def signLaw (u : ι → ℝ) (hu : ∀ i, |u i| ≤ 1) : PMF (Cube ι) :=
  PMF.ofFintype (fun z => ENNReal.ofReal (Row.weight u z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => Row.weight_nonneg u hu z), Row.sum_weight]
    norm_num)

/-- The real mass of each vertex is exactly its interpolation weight. -/
theorem signLaw_mass (u : ι → ℝ) (hu : ∀ i, |u i| ≤ 1) (z : Cube ι) :
    ((signLaw u hu) z).toReal = Row.weight u z := by
  change (ENNReal.ofReal (Row.weight u z)).toReal = Row.weight u z
  exact ENNReal.toReal_ofReal (Row.weight_nonneg u hu z)

/-- Under the joint law every product of one-coordinate tests has the product expectation.
The two one-bit probabilities are `(1+uᵢ)/2` and `(1-uᵢ)/2`. -/
theorem independent_signs (u : ι → ℝ) (hu : ∀ i, |u i| ≤ 1) (φ : ι → Bool → ℝ) :
    (∑ z : Cube ι, ((signLaw u hu) z).toReal * ∏ i, φ i (z i)) =
      ∏ i, ((1 + u i) / 2 * φ i false + (1 - u i) / 2 * φ i true) := by
  simp only [signLaw_mass, Row.weight, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : Bool) => ((1 + Row.sgn b * u i) / 2) * φ i b)]
  apply prod_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp [sub_eq_add_neg, add_comm]

/-- In particular the mean of the sign in each coordinate is its specified real value. -/
theorem coordinate_mean (u : ι → ℝ) (hu : ∀ i, |u i| ≤ 1) (i : ι) :
    (∑ z : Cube ι, ((signLaw u hu) z).toReal * Row.sgn (z i)) = u i := by
  simpa [signLaw_mass, Row.chi_eq_prod_sgn] using Row.sum_weight_mul_chi u {i}

/-- The extension at every point of the solid cube equals the original function's expectation
under the independent sign law at that point. -/
theorem expectation_formula (h : Cube ι → ℝ) (u : ι → ℝ) (hu : ∀ i, |u i| ≤ 1) :
    interpolate h u = ∑ z : Cube ι, ((signLaw u hu) z).toReal * h z := by
  simp only [signLaw_mass]
  calc
    interpolate h u = ∑ S, Bridge.fourier h S * ∑ z : Cube ι, Row.weight u z * chi S z := by
      simp [interpolate, evaluate, Row.sum_weight_mul_chi]
    _ = ∑ S, ∑ z : Cube ι, Row.weight u z * (Bridge.fourier h S * chi S z) := by
      apply sum_congr rfl
      intro S _
      rw [mul_sum]
      apply sum_congr rfl
      intro z _
      ring
    _ = ∑ z : Cube ι, ∑ S, Row.weight u z * (Bridge.fourier h S * chi S z) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro z _
      rw [← mul_sum, Bridge.fourier_inversion]

/-- The unique extension preserves the range bound on the entire closed solid cube. -/
theorem solid_cube_bound (h : Cube ι → ℝ) (hh : ∀ z, |h z| ≤ 1)
    (u : ι → ℝ) (hu : ∀ i, |u i| ≤ 1) : |interpolate h u| ≤ 1 := by
  refine Row.abs_multilinear_le_one (Bridge.fourier h) (fun z => ?_) u hu
  simpa only [Bridge.fourier_inversion] using hh z

end Qatlib.Papers.Influence26.InfluenceBound.Extension
