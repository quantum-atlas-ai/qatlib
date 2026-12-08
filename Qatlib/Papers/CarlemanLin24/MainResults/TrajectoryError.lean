/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.CarlemanLin24.MainResults.Source.SourceModel
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-!
# Carleman trajectory error in diagonal coordinates

[WuWangLi2024], Eqs. (18), (21), and (58), estimates the error of the forced
linear system. The exponential acts coordinatewise after diagonalization.
At truncation order one the forcing comes directly from the quadratic field
and the linear part's diagonalization is given by Assumption 1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open scoped BigOperators
open Set

namespace Qatlib.Papers.CarlemanLin24.MainResults

open Qatlib.Papers.CarlemanLin24.MainResults.Source

/-- A constant matrix maps a vector's derivative by the same matrix. -/
private theorem hasDerivAt_mulVec {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℂ) (u : ℝ → J → ℂ) (u' : J → ℂ) (s : ℝ)
    (hu : HasDerivAt u u' s) :
    HasDerivAt (fun t => M.mulVec (u t)) (M.mulVec u') s := by
  apply hasDerivAt_pi.mpr
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_pi.mp hu j).const_mul (M i j)

/-- A column-sum bound controls the source's vector ℓ¹ norm. -/
private theorem vecL1_mulVec_le {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℂ) (v : J → ℂ) :
    vecL1 (M.mulVec v) ≤ matOneNorm M * vecL1 v := by
  classical
  have hcol (j : J) : (∑ i, ‖M i j‖) ≤ matOneNorm M := by
    simpa only [matOneNorm, NNReal.coe_sum, coe_nnnorm] using
      (NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j => ∑ i, ‖M i j‖₊)
        (Finset.mem_univ j)))
  calc
    vecL1 (M.mulVec v) ≤ ∑ i, ∑ j, ‖M i j‖ * ‖v j‖ := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [Matrix.mulVec, dotProduct, norm_mul] using
        (norm_sum_le Finset.univ (fun j => M i j * v j))
    _ = ∑ j, (∑ i, ‖M i j‖) * ‖v j‖ := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ ∑ j, matOneNorm M * ‖v j‖ :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (norm_nonneg _)
    _ = matOneNorm M * vecL1 v := by rw [vecL1, Finset.mul_sum]

/-- The integrating factor gives the terminal value of a scalar forced
equation starting at zero. -/
private theorem scalar_variation_of_constants (d : ℂ) (u g : ℝ → ℂ) (T : ℝ)
    (hT : 0 ≤ T) (hu0 : u 0 = 0)
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (d * u t + g t) t)
    (hg : ContinuousOn g (Icc 0 T)) :
    u T = ∫ t in 0..T, Complex.exp (d * ((T - t : ℝ) : ℂ)) * g t := by
  let factor : ℝ → ℂ := fun t => Complex.exp (d * ((T - t : ℝ) : ℂ))
  have hf (t : ℝ) : HasDerivAt factor (factor t * -d) t := by
    have ht : HasDerivAt (fun s : ℝ => T - s) (-1 : ℝ) t := by
      simpa using (hasDerivAt_id t).const_sub T
    simpa [factor] using (ht.ofReal_comp.const_mul d).cexp
  have hderiv (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun s => factor s * u s) (factor t * g t) t := by
    convert (hf t).mul (hu t ht) using 1
    ring
  have hcf : ContinuousOn factor (Icc 0 T) :=
    fun t _ => (hf t).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun t => factor t * g t) (Icc 0 T) := hcf.mul hg
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hderiv t (by simpa only [uIcc_of_le hT] using ht))
    (hcont.intervalIntegrable_of_Icc hT)
  simpa [factor, hu0] using hint.symm

/-- Equation (21) in forcing-time coordinates. The diagonalization is
supplied as an exact matrix equality and the actual error solves the forced
system with zero initial error. -/
theorem diagonalized_error_integral {I : Type*} [Fintype I] [DecidableEq I]
    (A V Vinv : Matrix I I ℂ) (d : I → ℂ)
    (hV : V * Vinv = 1) (hVi : Vinv * V = 1)
    (hA : A = V * Matrix.diagonal d * Vinv)
    (error forcing : ℝ → I → ℂ) (T : ℝ) (hT : 0 ≤ T) (hzero : error 0 = 0)
    (herror : ∀ t ∈ Icc 0 T, HasDerivAt error (A.mulVec (error t) + forcing t) t)
    (hforcing : ContinuousOn forcing (Icc 0 T)) :
    error T = V.mulVec (fun j => ∫ t in 0..T,
      Complex.exp (d j * ((T - t : ℝ) : ℂ)) * Vinv.mulVec (forcing t) j) := by
  have hcomm : Vinv * A = Matrix.diagonal d * Vinv := by
    rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hVi, Matrix.one_mul]
  have hcoord (j : I) : Vinv.mulVec (error T) j =
      ∫ t in 0..T, Complex.exp (d j * ((T - t : ℝ) : ℂ)) * Vinv.mulVec (forcing t) j := by
    apply scalar_variation_of_constants _ _ _ _ hT
    · simp [hzero]
    · intro t ht
      have hd := hasDerivAt_pi.mp (hasDerivAt_mulVec Vinv error _ t (herror t ht)) j
      have hmul : Vinv.mulVec (A.mulVec (error t) + forcing t) =
          (Matrix.diagonal d).mulVec (Vinv.mulVec (error t)) + Vinv.mulVec (forcing t) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec]
      rw [hmul] at hd
      simpa only [Matrix.mulVec_diagonal, Pi.add_apply] using hd
    · simp only [Matrix.mulVec, dotProduct]
      exact continuousOn_finsetSum _ fun i _ =>
        continuousOn_const.mul ((continuous_apply i).comp_continuousOn hforcing)
  rw [← show Vinv.mulVec (error T) =
      (fun j => ∫ t in 0..T, Complex.exp (d j * ((T - t : ℝ) : ℂ)) *
        Vinv.mulVec (forcing t) j) from funext hcoord]
  rw [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]

/-- Nonpositive real parts make the diagonal exponential contractive.
The ℓ¹ estimate retains the norm integral of the actual forcing. -/
theorem diagonalized_error_le_forcing_integral {I : Type*} [Fintype I] [DecidableEq I]
    (A V Vinv : Matrix I I ℂ) (d : I → ℂ)
    (hV : V * Vinv = 1) (hVi : Vinv * V = 1) (hA : A = V * Matrix.diagonal d * Vinv)
    (hd : ∀ j, (d j).re ≤ 0)
    (error forcing : ℝ → I → ℂ) (T : ℝ) (hT : 0 ≤ T) (hzero : error 0 = 0)
    (herror : ∀ t ∈ Icc 0 T, HasDerivAt error (A.mulVec (error t) + forcing t) t)
    (hforcing : ContinuousOn forcing (Icc 0 T)) :
    vecL1 (error T) ≤ matOneNorm V * matOneNorm Vinv *
      (∫ t in 0..T, vecL1 (forcing t)) := by
  let g : ℝ → I → ℂ := fun t => Vinv.mulVec (forcing t)
  let h : I → ℝ → ℂ := fun j t => Complex.exp (d j * ((T - t : ℝ) : ℂ)) * g t j
  have hg (j : I) : ContinuousOn (fun t => g t j) (Icc 0 T) := by
    simp only [g, Matrix.mulVec, dotProduct]
    exact continuousOn_finsetSum _ fun i _ =>
      continuousOn_const.mul ((continuous_apply i).comp_continuousOn hforcing)
  have hh (j : I) : ContinuousOn (h j) (Icc 0 T) :=
    (by fun_prop : Continuous (fun t : ℝ => Complex.exp (d j * ((T - t : ℝ) : ℂ)))).continuousOn.mul
      (hg j)
  have hcoord (j : I) : ‖∫ t in 0..T, h j t‖ ≤ ∫ t in 0..T, ‖g t j‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hT).trans ?_
    refine intervalIntegral.integral_mono_on hT
      ((hh j).norm.intervalIntegrable_of_Icc hT) ((hg j).norm.intervalIntegrable_of_Icc hT) ?_
    intro t ht
    have hk : ‖Complex.exp (d j * ((T - t : ℝ) : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, ← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      simpa [Complex.mul_re] using mul_nonpos_of_nonpos_of_nonneg (hd j) (sub_nonneg.mpr ht.2)
    simp only [h, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hk
  have hsum : vecL1 (fun j => ∫ t in 0..T, h j t) ≤ ∫ t in 0..T, vecL1 (g t) := by
    unfold vecL1
    rw [intervalIntegral.integral_finsetSum fun j _ => (hg j).norm.intervalIntegrable_of_Icc hT]
    exact Finset.sum_le_sum fun j _ => hcoord j
  have hfL : ContinuousOn (fun t => vecL1 (forcing t)) (Icc 0 T) :=
    continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn hforcing).norm
  have hgL : ContinuousOn (fun t => vecL1 (g t)) (Icc 0 T) :=
    continuousOn_finsetSum _ fun i _ => (hg i).norm
  have hnorm (M : Matrix I I ℂ) : 0 ≤ matOneNorm M := NNReal.coe_nonneg _
  rw [diagonalized_error_integral A V Vinv d hV hVi hA error forcing T hT hzero herror hforcing]
  change vecL1 (V.mulVec (fun j => ∫ t in 0..T, h j t)) ≤ _
  calc
    _ ≤ matOneNorm V * vecL1 (fun j => ∫ t in 0..T, h j t) := vecL1_mulVec_le _ _
    _ ≤ matOneNorm V * (∫ t in 0..T, vecL1 (g t)) :=
      mul_le_mul_of_nonneg_left hsum (hnorm V)
    _ ≤ matOneNorm V * (∫ t in 0..T, matOneNorm Vinv * vecL1 (forcing t)) := by
      apply mul_le_mul_of_nonneg_left _ (hnorm V)
      exact intervalIntegral.integral_mono_on hT (hgL.intervalIntegrable_of_Icc hT)
        ((continuousOn_const.mul hfL).intervalIntegrable_of_Icc hT)
        (fun t _ => vecL1_mulVec_le Vinv (forcing t))
    _ = _ := by rw [intervalIntegral.integral_const_mul, mul_assoc]

/-- The quadratic tensor of a state has ℓ¹ norm equal to its squared ℓ¹ norm. -/
private theorem vecL1_quadratic_tensor {n : ℕ} (x : Vec n) :
    vecL1 (fun p : PairIdx n => x (p 0) * x (p 1)) = vecL1 x ^ 2 := by
  unfold vecL1
  calc
    _ = ∑ p : Fin n × Fin n, ‖x p.1‖ * ‖x p.2‖ := by
      apply Fintype.sum_equiv (finTwoArrowEquiv (Fin n))
      intro p
      exact norm_mul _ _
    _ = _ := by rw [Fintype.sum_prod_type, pow_two, Finset.sum_mul]; simp [Finset.mul_sum]

/-- The order-one case of Eq. (58), from the actual quadratic and linear
trajectory derivatives and their matching initial conditions. -/
theorem first_order_trajectory_error {n : ℕ} (F1 : Matrix (Fin n) (Fin n) ℂ)
    (F2 : Matrix (Fin n) (PairIdx n) ℂ) (W Winv : Matrix (Fin n) (Fin n) ℂ)
    (d : Fin n → ℂ) (Δ μ T : ℝ) (hT : 0 ≤ T)
    (hass : AssumptionOne F1 W Winv d Δ)
    (x y : ℝ → Vec n) (hinit : x 0 = y 0)
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (quadraticField F1 F2 (x t)) t)
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt y (F1.mulVec (y t)) t)
    (hbound : ∀ t ∈ Icc 0 T, vecL1 (x t) ≤ μ) :
    vecL1 (x T - y T) ≤ errorConstant W Winv F2 μ * T := by
  let forcing : ℝ → Vec n := fun t =>
    F2.mulVec (fun p : PairIdx n => x t (p 0) * x t (p 1))
  have hxe : ContinuousOn x (Icc 0 T) :=
    fun t ht => (hx t ht).continuousAt.continuousWithinAt
  have hfc : ContinuousOn forcing (Icc 0 T) := by
    apply continuousOn_pi.mpr
    intro i
    simp only [forcing, Matrix.mulVec, dotProduct]
    exact continuousOn_finsetSum _ fun p _ => continuousOn_const.mul
      (((continuous_apply (p 0)).comp_continuousOn hxe).mul
        ((continuous_apply (p 1)).comp_continuousOn hxe))
  have herr (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun s => x s - y s) (F1.mulVec (x t - y t) + forcing t) t := by
    apply hasDerivAt_pi.mpr
    intro i
    have hi := (hasDerivAt_pi.mp (hx t ht) i).sub (hasDerivAt_pi.mp (hy t ht) i)
    have hfun : (fun s : ℝ => x s i) - (fun s => y s i) = (fun s => x s i - y s i) := by
      funext s
      rfl
    rw [hfun] at hi
    simpa only [quadraticField, forcing, Matrix.mulVec_sub, Pi.add_apply,
      Pi.sub_apply, add_sub_right_comm] using hi
  have hbase := diagonalized_error_le_forcing_integral F1 W Winv d
    hass.left_inv hass.right_inv hass.diagonalizes hass.re_nonpos
    (fun t => x t - y t) forcing T hT (sub_eq_zero.mpr hinit) herr hfc
  have hF2 : 0 ≤ matOneNorm F2 := NNReal.coe_nonneg _
  have hpoint (t : ℝ) (ht : t ∈ Icc 0 T) : vecL1 (forcing t) ≤ matOneNorm F2 * μ ^ 2 := by
    refine (vecL1_mulVec_le _ _).trans (mul_le_mul_of_nonneg_left ?_ hF2)
    rw [vecL1_quadratic_tensor]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (hbound t ht) 2
  have hfL : ContinuousOn (fun t => vecL1 (forcing t)) (Icc 0 T) :=
    continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn hfc).norm
  have hsum : (∫ t in 0..T, vecL1 (forcing t)) ≤ (matOneNorm F2 * μ ^ 2) * T := by
    calc
      _ ≤ ∫ _ in 0..T, matOneNorm F2 * μ ^ 2 :=
        intervalIntegral.integral_mono_on hT (hfL.intervalIntegrable_of_Icc hT)
          (continuousOn_const.intervalIntegrable_of_Icc hT) hpoint
      _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm T]
  have hW : 0 ≤ matOneNorm W := NNReal.coe_nonneg _
  have hWi : 0 ≤ matOneNorm Winv := NNReal.coe_nonneg _
  refine hbase.trans ((mul_le_mul_of_nonneg_left hsum (mul_nonneg hW hWi)).trans_eq ?_)
  unfold errorConstant kappa1
  ring

end Qatlib.Papers.CarlemanLin24.MainResults
