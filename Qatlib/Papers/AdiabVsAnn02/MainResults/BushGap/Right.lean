/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Split
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Strip
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Ranges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A lower bound on the driver in the high-weight well

Only small leaf couplings occur in a trial supported to the right of
the cut. The root term is nonnegative. A separate state supported at
the very last layer gives a competing upper estimate.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

variable {ε : ℝ} {m : ℕ}

private theorem spin_right (hε : 0 ≤ ε) (hw : 5*(m:ℝ) ≤ n*ε^2)
    (v : Fin (n+1) → ℝ) (hv : ∀ i : Fin (n+1), i.val ≤ divide n m → v i = 0) :
    mean v (spinSx n) ≤ ε*n*Inertia.mass v := by
  have hh (i : Fin n) : edge n i.val * v i.castSucc * v i.succ ≤
      ε*n/2 * ((v i.castSucc)^2 + (v i.succ)^2) := by
    by_cases h : i.val ≤ divide n m
    · rw [hv i.castSucc h,mul_zero,zero_mul]
      positivity
    have he := edge_small hε hw i.isLt (by unfold divide at h; omega)
    have ha := mul_nonneg (show 0 ≤ edge n i.val from Real.sqrt_nonneg _)
      (sq_nonneg (v i.castSucc-v i.succ))
    linarith only [ha,mul_le_mul_of_nonneg_right he
      (add_nonneg (sq_nonneg (v i.castSucc)) (sq_nonneg (v i.succ)))]
  have hl : (∑ i : Fin n, (v i.castSucc)^2) ≤ Inertia.mass v := by
    rw [Inertia.mass,Fin.sum_univ_castSucc]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hr : (∑ i : Fin n, (v i.succ)^2) ≤ Inertia.mass v := by
    rw [Inertia.mass,Fin.sum_univ_succ]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [Inertia.transverse]
  refine (sum_le_sum (s := univ) (fun i _ => hh i)).trans ?_
  rw [← mul_sum,sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add hl hr)
    (by positivity : 0 ≤ ε*n/2)).trans_eq (by ring)

/-- Every normalized vector supported above the cut pays nearly
n/2 in the transverse driver, uniformly in the root state. -/
theorem driver_right (hd : 0 ≤ d) (hε : 0 ≤ ε)
    (hw : 5*(m:ℝ) ≤ n*ε^2) {v : Site n → ℝ}
    (hv : ∑ i, (right (divide n m) v i)^2 = 1) :
    (1/2-ε)*n ≤ mean (right (divide n m) v) (bushH0Lam n d) := by
  let w := right (divide n m) v
  have ht (a : Fin 2) :
      mean (branch w a) (spinSx n) ≤ ε*n*Inertia.mass (branch w a) :=
    spin_right hε hw _ (fun i hi => by simp [branch,w,right,hi])
  have hu := congrArg (fun t => (1/2-ε)*n*t) ((branch_mass w).trans hv)
  change _ ≤ mean w (bushH0Lam n d)
  rw [driver_mean,Inertia.driver,Inertia.driver]
  have hh : 0 ≤ strength n d / 2 * (∑ i, (w (0,i)-w (1,i))^2) :=
    mul_nonneg (by unfold strength; positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  linarith only [ht 0,ht 1,hu,hh]

/-- The balanced root with all leaves true has driver energy n/2
and diagonal energy one half for every root multiplier. -/
theorem last_energy (n : ℕ) (d s : ℝ) :
    mean (joint n (Real.pi/2) Real.pi) (bushHLam n d s) = drive s * n + s/2 := by
  have he (a : Fin 2) : branch (joint n (Real.pi/2) Real.pi) a =
      (Real.sqrt 2/2) • state n Real.pi := by
    funext i
    simp only [branch,joint,root,show Real.pi/2/2 = Real.pi/4 by ring,
      Real.sin_pi_div_four,Real.cos_pi_div_four,ite_self,Pi.smul_apply,smul_eq_mul]
  have hh (i : Fin (n+1)) : joint n (Real.pi/2) Real.pi (0,i) =
      joint n (Real.pi/2) Real.pi (1,i) := congrFun ((he 0).trans (he 1).symm) i
  rw [bushHLam,mean_add,mean_smul,mean_smul,bush_problem,driver_mean,he,he,
    Inertia.scale_mean,unit_mean]
  simp only [hh,sub_self,zero_pow (by decide : 2 ≠ 0),sum_const_zero,mul_zero,
    Real.sin_pi,Real.cos_pi_div_two,show Real.pi/2/2 = Real.pi/4 by ring,
    Real.sin_pi_div_four,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),drive]
  ring

/-- Another exact variational upper bound on the physical ground energy. -/
theorem ground_last {v : Site n → ℝ} (hv : Ground (bushHLam n d s) v) :
    mean v (bushHLam n d s) ≤ drive s * n + s/2 :=
  (hv.2 _ (joint_norm n (Real.pi/2) Real.pi)).trans_eq (last_energy n d s)

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
