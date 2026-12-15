/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpInvReqTang26.Reductions.GKKTHaarRotation
public import Qatlib.Papers.AmpInvReqTang26.Reductions.GKKTGaussianPi
public import Qatlib.Concepts.Query.Oracles.CompressedQuery.CyclicRecord.Action
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-!
# Exact overlap moments of the actual Haar measurement basis

Section VII.D in [Guţă, Kahn, Kueng, and Tropp](https://arxiv.org/abs/1809.11162v1)
uses a coordinate of a uniform complex unit vector. To compute its
moments, integrate the weighted coordinate of Vx in two orders. The
unitary gate preserves Euclidean volume and the Gaussian radial weight.
At a fixed nonzero x, Haar invariance identifies the direction with a
known column. The ratio of the resulting Gaussian integrals gives the
Haar moment in every positive dimension.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix MeasureTheory WithLp
open scoped BigOperators Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Trainability23.HaarAverages (haarUnitaryGroup haarUnitaryGroup_univ)
open Qatlib.Concepts.CompressedQuery.CyclicRecord (matrixAction matrixAction_apply)

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

local instance momentsMatrixMeasurable (m n : Type*) [Fintype m] [Fintype n] :
    MeasurableSpace (Matrix m n ℂ) :=
  inferInstanceAs (MeasurableSpace (m → n → ℂ))

local instance momentsMatrixBorel (m n : Type*) [Fintype m] [Fintype n] :
    BorelSpace (Matrix m n ℂ) :=
  inferInstanceAs (BorelSpace (m → n → ℂ))

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The action of the sampled gate is a real isometry on the complex coordinate space. -/
private def gkktHaarAction (V : Matrix.unitaryGroup I ℂ) :
    EuclideanSpace ℂ I ≃ₗᵢ[ℝ] EuclideanSpace ℂ I :=
  let A := matrixAction (V : Matrix I I ℂ) (by
    have h : (V : Matrix I I ℂ)ᴴ * (V : Matrix I I ℂ) = 1 :=
      Unitary.star_mul_self_of_mem V.property
    convert h using 1
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij])
  ⟨A.toLinearEquiv.restrictScalars ℝ, A.norm_map⟩

/-- The isometry uses the original gate application on each coordinate. -/
private theorem gkkt_haar_action_apply (V : Matrix.unitaryGroup I ℂ)
    (x : EuclideanSpace ℂ I) (k : I) :
    gkktHaarAction V x k = ApplyGate (V : Matrix I I ℂ) (WithLp.ofLp x) k := rfl

/-- Continuous test functions of the actual normalized-direction overlap can be integrated
against ordinary real Haar expectation. -/
private theorem gkkt_haar_direction_integral (z : QState I) (hz : Normalized z)
    (k l : I) (p : ℕ) :
    (∫ V : Matrix.unitaryGroup I ℂ, ‖ApplyGate (V : Matrix I I ℂ) z k‖ ^ (2 * p)
      ∂haarUnitaryGroup I) =
    ∫ V : Matrix.unitaryGroup I ℂ, ‖(V : Matrix I I ℂ) k l‖ ^ (2 * p) ∂haarUnitaryGroup I := by
  have hentry (j : I) : Continuous (fun V : Matrix.unitaryGroup I ℂ => (V : Matrix I I ℂ) k j) :=
    ((continuous_apply j : Continuous (fun x : I → ℂ => x j)).comp
      (continuous_apply k : Continuous (fun x : I → I → ℂ => x k))).comp continuous_subtype_val
  have hgate : Continuous (fun V : Matrix.unitaryGroup I ℂ => ApplyGate (V : Matrix I I ℂ) z k) := by
    unfold ApplyGate Matrix.mulVec dotProduct
    exact continuous_finsetSum _ (fun j _ => (hentry j).mul continuous_const)
  have hleft : Continuous (fun V : Matrix.unitaryGroup I ℂ =>
      ‖ApplyGate (V : Matrix I I ℂ) z k‖ ^ (2 * p)) := hgate.norm.pow _
  have hright : Continuous (fun V : Matrix.unitaryGroup I ℂ =>
      ‖(V : Matrix I I ℂ) k l‖ ^ (2 * p)) := (hentry l).norm.pow _
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun V => by positivity))
      hleft.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun V => by positivity))
      hright.aestronglyMeasurable]
  exact congrArg ENNReal.toReal
    (gkkt_haar_direction_test z hz k l (fun c => ENNReal.ofReal (‖c‖ ^ (2 * p))))

/-- The overlap at a fixed Euclidean vector is its norm power times the unit-input moment. -/
private theorem gkkt_haar_gauss_fixed_vector (x : EuclideanSpace ℂ I) (k l : I) (p : ℕ) :
    (∫ V : Matrix.unitaryGroup I ℂ, ‖gkktHaarAction V x k‖ ^ (2 * p) ∂haarUnitaryGroup I) =
      ‖x‖ ^ (2 * p) *
        ∫ V : Matrix.unitaryGroup I ℂ, ‖(V : Matrix I I ℂ) k l‖ ^ (2 * p)
          ∂haarUnitaryGroup I := by
  by_cases hx : x = 0
  · subst x
    by_cases hp : p = 0
    · subst p
      simp
    · have hp' : 2 * p ≠ 0 := by omega
      simp [zero_pow hp']
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let y : EuclideanSpace ℂ I := ((‖x‖ : ℂ)⁻¹) • x
  have hy : ‖y‖ = 1 := by
    dsimp [y]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnorm,
      inv_mul_cancel₀ hnorm.ne']
  have hscale : ((‖x‖ : ℂ)) • y = x := by
    have h : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hnorm.ne'
    simp [y, smul_smul, mul_inv_cancel₀ h]
  have hy' : Normalized (WithLp.ofLp y) := by
    change (∑ i, ‖y i‖ ^ 2) = 1
    rw [← EuclideanSpace.norm_sq_eq, hy, one_pow]
  have hentry (V : Matrix.unitaryGroup I ℂ) :
      ‖gkktHaarAction V x k‖ ^ (2 * p) =
        ‖x‖ ^ (2 * p) * ‖ApplyGate (V : Matrix I I ℂ) (WithLp.ofLp y) k‖ ^ (2 * p) := by
    rw [gkkt_haar_action_apply]
    have heq : ApplyGate (V : Matrix I I ℂ) (WithLp.ofLp x) k =
        (‖x‖ : ℂ) * ApplyGate (V : Matrix I I ℂ) (WithLp.ofLp y) k := by
      calc
        _ = ApplyGate (V : Matrix I I ℂ) (WithLp.ofLp ((‖x‖ : ℂ) • y)) k := by rw [hscale]
        _ = _ := by simp [ApplyGate, Matrix.mulVec_smul]
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnorm, mul_pow]
  simp_rw [hentry, integral_const_mul, gkkt_haar_direction_integral _ hy' k l p]

/-- Every coordinate of a Haar unitary has the exact complex-sphere squared-overlap moment.
The formula includes dimension one and moment zero. -/
theorem gkkt_haar_entry_moment (k l : I) (p : ℕ) :
    (∫ V : Matrix.unitaryGroup I ℂ, ‖(V : Matrix I I ℂ) k l‖ ^ (2 * p) ∂haarUnitaryGroup I) =
    (p.factorial : ℝ) * (Fintype.card I - 1).factorial / (Fintype.card I - 1 + p).factorial := by
  let : Nonempty I := ⟨k⟩
  let μ := haarUnitaryGroup I
  let d := Fintype.card I - 1
  have hdim : Module.finrank ℝ (EuclideanSpace ℂ I) = 2 * (d + 1) := by
    rw [finrank_real_of_complex, finrank_euclideanSpace]
    exact congrArg (2 * ·) (Nat.sub_add_cancel Fintype.card_pos).symm
  let : IsProbabilityMeasure μ := ⟨haarUnitaryGroup_univ I⟩
  let φ (V : Matrix.unitaryGroup I ℂ) (x : EuclideanSpace ℂ I) : ℝ :=
    ‖gkktHaarAction V x k‖ ^ (2 * p) * Real.exp (-(‖x‖ ^ 2))
  let g (x : EuclideanSpace ℂ I) : ℝ := ‖x‖ ^ (2 * p) * Real.exp (-(‖x‖ ^ 2))
  have hvol : Integrable g (volume : Measure (EuclideanSpace ℂ I)) :=
    gkkt_radial_gaussian_integrable volume d p hdim
  have hc : Continuous (Function.uncurry φ) := by
    have hentry (j : I) :
        Continuous (fun vx : Matrix.unitaryGroup I ℂ × EuclideanSpace ℂ I => (vx.1 : Matrix I I ℂ) k j) :=
      (((continuous_apply j : Continuous (fun x : I → ℂ => x j)).comp
        (continuous_apply k : Continuous (fun x : I → I → ℂ => x k))).comp
        continuous_subtype_val).comp continuous_fst
    have hgate : Continuous (fun vx : Matrix.unitaryGroup I ℂ × EuclideanSpace ℂ I =>
        ApplyGate (vx.1 : Matrix I I ℂ) (WithLp.ofLp (vx.2 : EuclideanSpace ℂ I)) k) := by
      unfold ApplyGate Matrix.mulVec dotProduct
      exact continuous_finsetSum _ (fun j _ => (hentry j).mul (by fun_prop))
    have hexp : Continuous (fun vx : Matrix.unitaryGroup I ℂ × EuclideanSpace ℂ I => Real.exp (-(‖vx.2‖ ^ 2))) := by
      fun_prop
    have hmul : Continuous (fun vx : Matrix.unitaryGroup I ℂ × EuclideanSpace ℂ I =>
        ‖ApplyGate (vx.1 : Matrix I I ℂ) (WithLp.ofLp (vx.2 : EuclideanSpace ℂ I)) k‖ ^ (2 * p) *
          Real.exp (-(‖vx.2‖ ^ 2))) := (hgate.norm.pow (2 * p)).mul hexp
    change Continuous (fun vx : Matrix.unitaryGroup I ℂ × EuclideanSpace ℂ I => φ vx.1 vx.2)
    simp only [φ, gkkt_haar_action_apply]
    exact hmul
  have hi : Integrable (Function.uncurry φ) (μ.prod (volume : Measure (EuclideanSpace ℂ I))) := by
    apply (hvol.comp_snd μ).mono hc.aestronglyMeasurable
    refine Filter.Eventually.of_forall (fun vx => ?_)
    have hnorm : ‖gkktHaarAction vx.1 vx.2 k‖ ≤ ‖vx.2‖ :=
      (PiLp.norm_apply_le _ _).trans_eq ((gkktHaarAction vx.1).norm_map _)
    change |φ vx.1 vx.2| ≤ |g vx.2|
    rw [abs_of_nonneg (by dsimp [φ]; positivity), abs_of_nonneg (by dsimp [g]; positivity)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm _) (Real.exp_pos _).le
  let M := ∫ V : Matrix.unitaryGroup I ℂ, ‖(V : Matrix I I ℂ) k l‖ ^ (2 * p) ∂μ
  let G := ∫ x : EuclideanSpace ℂ I, Real.exp (-(‖x‖ ^ 2))
  have hfirst (V : Matrix.unitaryGroup I ℂ) : (∫ x : EuclideanSpace ℂ I, φ V x) = (p.factorial : ℝ) * G := by
    let A := gkktHaarAction V
    let f (x : EuclideanSpace ℂ I) : ℝ := ‖x k‖ ^ (2 * p) * Real.exp (-(‖x‖ ^ 2))
    have hcomp (x : EuclideanSpace ℂ I) : φ V x = f (A x) := by
      change ‖A x k‖ ^ (2 * p) * Real.exp (-(‖x‖ ^ 2)) =
        ‖A x k‖ ^ (2 * p) * Real.exp (-(‖A x‖ ^ 2))
      rw [A.norm_map]
    simp_rw [hcomp]
    rw [A.measurePreserving.integral_comp A.toMeasurableEquiv.measurableEmbedding]
    exact gkkt_euclidean_gaussian_coordinate_moment k p
  have hsecond (x : EuclideanSpace ℂ I) : (∫ V, φ V x ∂μ) = M * g x := by
    rw [show (fun V => φ V x) =
      (fun V => ‖gkktHaarAction V x k‖ ^ (2 * p) * Real.exp (-(‖x‖ ^ 2))) from rfl,
      integral_mul_const, gkkt_haar_gauss_fixed_vector x k l p]
    dsimp [M, g, μ]
    ring
  have hratio : (p.factorial : ℝ) * G = M * ∫ x : EuclideanSpace ℂ I, g x := by
    calc
      _ = ∫ V, (∫ x : EuclideanSpace ℂ I, φ V x) ∂μ := by simp only [hfirst, integral_const, probReal_univ, one_smul]
      _ = ∫ x : EuclideanSpace ℂ I, (∫ V, φ V x ∂μ) := integral_integral_swap hi
      _ = _ := by simp_rw [hsecond, integral_const_mul]
  let c := (d + 1 : ℝ) * (volume : Measure (EuclideanSpace ℂ I)).real (Metric.ball 0 1)
  have hcpos : 0 < c := by
    apply mul_pos (by positivity)
    apply ENNReal.toReal_pos
    · exact (Metric.measure_ball_pos (volume : Measure (EuclideanSpace ℂ I)) 0 zero_lt_one).ne'
    · exact measure_ball_lt_top.ne
  have hG : G = c * d.factorial := by
    simpa only [Nat.mul_zero, pow_zero, one_mul, Nat.add_zero] using
      gkkt_radial_gaussian_moment (volume : Measure (EuclideanSpace ℂ I)) d 0 hdim
  have hg : (∫ x : EuclideanSpace ℂ I, g x) = c * (d + p).factorial :=
    gkkt_radial_gaussian_moment (volume : Measure (EuclideanSpace ℂ I)) d p hdim
  rw [hG, hg] at hratio
  change M = (p.factorial : ℝ) * d.factorial / (d + p).factorial
  apply (eq_div_iff (by positivity : (↑(d + p).factorial : ℝ) ≠ 0)).mpr
  apply mul_left_cancel₀ hcpos.ne'
  linear_combination -hratio

/-- The overlap with a fixed unit vector under the actual unweighted retained-vector law
has the exact squared-overlap moment of a complex Haar sphere. -/
theorem gkkt_haar_overlap_moment (k : I) (z : QState I) (hz : Normalized z) (p : ℕ) :
    (∫ v, ‖Qatlib.Foundations.PureStateMath.Inner v z‖ ^ (2 * p) ∂gkktHaarVectorLaw k) =
    (p.factorial : ℝ) * (Fintype.card I - 1).factorial / (Fintype.card I - 1 + p).factorial := by
  have hinner : Continuous (fun v : QState I => Qatlib.Foundations.PureStateMath.Inner v z) := by
    unfold Qatlib.Foundations.PureStateMath.Inner dotProduct
    exact continuous_finsetSum _ (fun i _ =>
      ((continuous_star.comp (continuous_apply i)).mul continuous_const))
  have hpow : Continuous (fun v : QState I =>
      ‖Qatlib.Foundations.PureStateMath.Inner v z‖ ^ (2 * p)) := hinner.norm.pow _
  rw [gkktHaarVectorLaw, integral_map_of_stronglyMeasurable (μ := haarUnitaryGroup I)
    (gkkt_haar_basis_vector_measurable k) hpow.stronglyMeasurable]
  have hborn (V : Matrix.unitaryGroup I ℂ) :
      Qatlib.Foundations.PureStateMath.Inner (gkktHaarBasisVector V k) z =
        ApplyGate (V : Matrix I I ℂ) z k := by
    simp [gkktHaarBasisVector, Qatlib.Foundations.PureStateMath.Inner, ApplyGate,
      Matrix.mulVec, dotProduct]
  simp_rw [hborn]
  exact (gkkt_haar_direction_integral z hz k k p).trans (gkkt_haar_entry_moment k k p)

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
