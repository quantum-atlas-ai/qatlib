/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Trainability23.HaarAverages.HaarMeasure
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Group.LIntegral

@[expose] public section

/-!
# The Born-weighted law of a Haar basis measurement

The uniform POVM used by
[Guţă, Kahn, Kueng, and Tropp](https://arxiv.org/abs/1809.11162v1),
Section III.A and Theorem 5, is physically realized by a Haar basis
measurement in
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2),
Proposition 2.2. We draw a Haar gate, actually apply it to the input,
measure a computational outcome and retain the corresponding basis
vector. Summing the Born weights over the outcomes gives the density
d times the squared overlap relative to an unweighted Haar basis vector.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix MeasureTheory
open scoped BigOperators ENNReal Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Trainability23.HaarAverages (haarUnitaryGroup haarUnitaryGroup_isHaarMeasure
  haarUnitaryGroup_univ)

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

local instance gkktMatrixMeasurable (m n : Type*) [Fintype m] [Fintype n] :
    MeasurableSpace (Matrix m n ℂ) :=
  inferInstanceAs (MeasurableSpace (m → n → ℂ))

local instance gkktMatrixBorel (m n : Type*) [Fintype m] [Fintype n] :
    BorelSpace (Matrix m n ℂ) :=
  inferInstanceAs (BorelSpace (m → n → ℂ))

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The input basis vector associated with computational outcome k after applying V. -/
def gkktHaarBasisVector (V : Matrix.unitaryGroup I ℂ) (k : I) : QState I :=
  fun j => star ((V : Matrix I I ℂ) k j)

/-- The basis-vector map is measurable in the sampled unitary. -/
theorem gkkt_haar_basis_vector_measurable (k : I) :
    Measurable (fun V : Matrix.unitaryGroup I ℂ => gkktHaarBasisVector V k) := by
  apply Measurable.of_eval
  intro j
  have hk : Continuous (fun A : I → I → ℂ => A k) := continuous_apply k
  have hj : Continuous (fun x : I → ℂ => x j) := continuous_apply j
  have h : Continuous (fun V : Matrix.unitaryGroup I ℂ => (V : Matrix I I ℂ) k j) :=
    (hj.comp hk).comp continuous_subtype_val
  exact (continuous_star.comp h).measurable

/-- Every retained basis vector is normalized because it is the inverse image of a ket. -/
theorem gkkt_haar_basis_vector_normalized (V : Matrix.unitaryGroup I ℂ) (k : I) :
    Normalized (gkktHaarBasisVector V k) := by
  have hV : (V : Matrix I I ℂ)ᴴ ∈ Matrix.unitaryGroup I ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem V.property
  have heq : gkktHaarBasisVector V k = ApplyGate (V : Matrix I I ℂ)ᴴ (Ket k) := by
    funext j
    exact (applyGate_eq_mulVec_ket (V : Matrix I I ℂ)ᴴ k j).symm
  rw [heq]
  exact normalized_applyGate hV (normalized_ket k)

/-- The squared overlap of the retained vector with the prepared state, as a density. -/
noncomputable def gkktBornWeight (ψ v : QState I) : ℝ≥0∞ :=
  ENNReal.ofReal (‖Qatlib.Foundations.PureStateMath.Inner v ψ‖ ^ 2)

omit [DecidableEq I] in
/-- The density used to weight the Haar vector measure is measurable. -/
theorem gkkt_born_weight_measurable (ψ : QState I) : Measurable (gkktBornWeight ψ) := by
  unfold gkktBornWeight
  apply ENNReal.measurable_ofReal.comp
  have hinner : Continuous (fun v : QState I => Qatlib.Foundations.PureStateMath.Inner v ψ) := by
    unfold Qatlib.Foundations.PureStateMath.Inner dotProduct
    exact continuous_finsetSum _ (fun i _ =>
      ((continuous_star.comp (continuous_apply i)).mul continuous_const))
  exact (hinner.norm.pow 2).measurable

/-- Measuring the actual output vector applies the displayed density to the retained basis vector. -/
theorem gkkt_born_weight_actual (ψ : QState I) (V : Matrix.unitaryGroup I ℂ) (k : I) :
    gkktBornWeight ψ (gkktHaarBasisVector V k) =
      ENNReal.ofReal (BornProb (ApplyGate (V : Matrix I I ℂ) ψ) k) := by
  simp [gkktBornWeight, gkktHaarBasisVector, Qatlib.Foundations.PureStateMath.Inner, ApplyGate, Matrix.mulVec, BornProb, dotProduct]

/-- The unweighted Haar vector law, obtained by retaining one specified basis vector. -/
noncomputable def gkktHaarVectorLaw (k : I) : Measure (QState I) :=
  Measure.map (fun V => gkktHaarBasisVector V k) (haarUnitaryGroup I)

/-- Draw Haar V, make a computational measurement on Vψ, and return its associated basis vector.
Each term is the push-forward of the joint law with that measurement outcome. -/
noncomputable def gkktHaarMeasurementLaw (ψ : QState I) : Measure (QState I) :=
  ∑ k : I, Measure.map (fun V => gkktHaarBasisVector V k)
    ((haarUnitaryGroup I).withDensity
      (fun V => ENNReal.ofReal (BornProb (ApplyGate (V : Matrix I I ℂ) ψ) k)))

/-- Swapping two computational outcomes on the actual gate swaps the retained basis vectors. -/
private theorem gkkt_haar_basis_swap (V : Matrix.unitaryGroup I ℂ) (k l : I) :
    let S : Matrix.unitaryGroup I ℂ :=
      ⟨permMatrix (Equiv.swap k l), permMatrix_unitary (Equiv.swap_apply_self k l)⟩
    gkktHaarBasisVector (S * V) k = gkktHaarBasisVector V l := by
  intro S
  have hEntry (j : I) : ((S : Matrix I I ℂ) * (V : Matrix I I ℂ)) k j = (V : Matrix I I ℂ) l j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single l]
    · simp [S, permMatrix]
    · intro i _ hi
      have hswap : k ≠ Equiv.swap k l i := by
        intro h
        have heq : Equiv.swap k l l = Equiv.swap k l i := by simpa using h
        exact hi ((Equiv.swap k l).injective heq).symm
      simp [S, permMatrix, hswap]
    · intro hl
      exact (hl (Finset.mem_univ l)).elim
  funext j
  change star (((S : Matrix I I ℂ) * (V : Matrix I I ℂ)) k j) = star ((V : Matrix I I ℂ) l j)
  rw [hEntry]

/-- All retained basis vectors have the same unweighted Haar distribution, by left invariance. -/
theorem gkkt_haar_basis_lintegral_eq (k l : I) (f : QState I → ℝ≥0∞) :
    (∫⁻ V : Matrix.unitaryGroup I ℂ, f (gkktHaarBasisVector V k) ∂haarUnitaryGroup I) =
    ∫⁻ V : Matrix.unitaryGroup I ℂ, f (gkktHaarBasisVector V l) ∂haarUnitaryGroup I := by
  let : (haarUnitaryGroup I).IsHaarMeasure := haarUnitaryGroup_isHaarMeasure I
  let S : Matrix.unitaryGroup I ℂ :=
    ⟨permMatrix (Equiv.swap k l), permMatrix_unitary (Equiv.swap_apply_self k l)⟩
  calc
    _ = ∫⁻ V : Matrix.unitaryGroup I ℂ, f (gkktHaarBasisVector (S * V) k) ∂haarUnitaryGroup I :=
      (lintegral_mul_left_eq_self (μ := haarUnitaryGroup I)
        (fun V => f (gkktHaarBasisVector V k)) S).symm
    _ = _ := lintegral_congr (fun V => congrArg f (gkkt_haar_basis_swap V k l))

/-- Integrating a nonnegative test over the physical law sums the conditional Born contributions. -/
theorem gkkt_haar_measurement_lintegral (ψ : QState I) (f : QState I → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ v, f v ∂gkktHaarMeasurementLaw ψ) =
      ∑ k : I, ∫⁻ V : Matrix.unitaryGroup I ℂ,
        gkktBornWeight ψ (gkktHaarBasisVector V k) * f (gkktHaarBasisVector V k) ∂haarUnitaryGroup I := by
  rw [gkktHaarMeasurementLaw, lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro k _
  have hvector := gkkt_haar_basis_vector_measurable k
  rw [lintegral_map (μ := (haarUnitaryGroup I).withDensity
    (fun V => ENNReal.ofReal (BornProb (ApplyGate (V : Matrix I I ℂ) ψ) k))) hf hvector]
  have heq : (fun V : Matrix.unitaryGroup I ℂ =>
      ENNReal.ofReal (BornProb (ApplyGate (V : Matrix I I ℂ) ψ) k)) =
      fun V => gkktBornWeight ψ (gkktHaarBasisVector V k) :=
    funext (fun V => (gkkt_born_weight_actual ψ V k).symm)
  rw [heq]
  exact lintegral_withDensity_eq_lintegral_mul _
    ((gkkt_born_weight_measurable ψ).comp hvector) (hf.comp hvector)

/-- The actual random-basis Born law is the dimension times the squared-overlap weighted
unweighted Haar basis-vector law. No design or moment hypothesis is used. -/
theorem gkkt_haar_measurement_weighted (ψ : QState I) (k : I) :
    gkktHaarMeasurementLaw ψ =
      (Fintype.card I : ℝ≥0∞) • (gkktHaarVectorLaw k).withDensity (gkktBornWeight ψ) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [gkkt_haar_measurement_lintegral ψ f hf, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ (gkkt_born_weight_measurable ψ) hf]
  rw [gkktHaarVectorLaw, lintegral_map (μ := haarUnitaryGroup I)
    ((gkkt_born_weight_measurable ψ).mul hf) (gkkt_haar_basis_vector_measurable k)]
  simp only [Pi.mul_apply]
  have heq (l : I) :
      (∫⁻ V : Matrix.unitaryGroup I ℂ, gkktBornWeight ψ (gkktHaarBasisVector V l) *
        f (gkktHaarBasisVector V l) ∂haarUnitaryGroup I) =
       ∫⁻ V : Matrix.unitaryGroup I ℂ, gkktBornWeight ψ (gkktHaarBasisVector V k) *
        f (gkktHaarBasisVector V k) ∂haarUnitaryGroup I :=
    gkkt_haar_basis_lintegral_eq l k (fun v => gkktBornWeight ψ v * f v)
  simp_rw [heq]
  simp [nsmul_eq_mul, smul_eq_mul]

/-- The physical measurement law of a normalized input has mass one. -/
theorem gkkt_haar_measurement_univ (ψ : QState I) (hψ : Normalized ψ) :
    gkktHaarMeasurementLaw ψ Set.univ = 1 := by
  have h := gkkt_haar_measurement_lintegral ψ (fun _ => 1) measurable_const
  simp only [lintegral_const, one_mul, mul_one] at h
  rw [h, ← lintegral_finsetSum (μ := haarUnitaryGroup I) Finset.univ
    (f := fun k V => gkktBornWeight ψ (gkktHaarBasisVector V k))
    (fun k _ => (gkkt_born_weight_measurable ψ).comp (gkkt_haar_basis_vector_measurable k))]
  calc
    _ = ∫⁻ _ : Matrix.unitaryGroup I ℂ, (1 : ℝ≥0∞) ∂haarUnitaryGroup I := by
      apply lintegral_congr
      intro V
      simp_rw [gkkt_born_weight_actual]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => bornProb_nonneg _ k)]
      have hV := normalized_applyGate V.property hψ
      change (∑ k : I, BornProb (ApplyGate (V : Matrix I I ℂ) ψ) k) = 1 at hV
      rw [hV, ENNReal.ofReal_one]
    _ = _ := by simp [haarUnitaryGroup_univ]

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
