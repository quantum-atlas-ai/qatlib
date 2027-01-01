/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapInterface
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The actual and auxiliary evolutions disagree only at two suppressed entries
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {s δ : ℝ}


/-- Bound for the interface applied to a localized operator with
unit prefactor. The depth floor covers all sizes. -/
def leak (n : ℕ) := 2*(n:ℝ)^3*decayRate^(n/100)

/-- The interface constant is nonnegative. -/
theorem leak_nonneg (n : ℕ) : 0 ≤ leak n :=
  mul_nonneg (by positivity) (pow_nonneg decay_bounds.1.le _)

private theorem cut_hopping (hn : 10000 ≤ n) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖(hopping n (cut n) s:ℂ)‖ ≤ (n:ℝ)^3 := by
  have hi := (cut_inside hn).1
  have hh : Interior n (cut n) 0 := by unfold Interior at *;omega
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hopping_nonneg _ _ hs.2)]
  exact (le_add_of_nonneg_left (hopping_nonneg _ _ hs.2)).trans (hopping_bound hn hh hs)

/-- The norm of the full mismatch on a localized operator is
exponentially small, even though its ambient norm grows cubically. -/
theorem Localized.leakage {A : Op n} {K : ℝ} (h : Localized A K) (hk : 0 ≤ K)
    (hn : 10000 ≤ n) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖defect n s*A‖ ≤ leak n*K := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (leak_nonneg _) hk)
  intro v
  have he (i : Fin (n+1)) (hi : Interior n i.val (n/100)) :
      ‖(hopping n (cut n) s:ℂ)*A v i‖ ≤
        (n:ℝ)^3*(K*decayRate^(n/100)*‖v‖) := by
    rw [norm_mul]
    exact mul_le_mul (cut_hopping hn hs)
      ((row_estimate A i v).trans (mul_le_mul_of_nonneg_right (h _ i hi) (norm_nonneg _)))
      (norm_nonneg _) (by positivity)
  change ‖defect n s (A v)‖ ≤ _
  rw [defect_apply hn]
  refine (norm_sub_le _ _).trans ?_
  simp only [EuclideanSpace.single,PiLp.norm_single]
  refine (add_le_add (he (lastLeft hn) (cut_inside hn).1)
    (he (firstRight hn) (cut_inside hn).2.1)).trans_eq ?_
  unfold leak
  ring

/-- The ground projection itself has exponentially small mismatch. -/
theorem ground_leak (hr : Ready n δ) (hδ : δ ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) :
    ‖defect n ((1-δ)*s)*(early hr hδ).P s‖ ≤ leak n := by
  simpa only [mul_one] using
    (early_local hr hδ hs).leakage zero_le_one hr.1 (prefix_mem hδ hs)

/-- The corresponding mismatch for the first physical-time correction
costs an additional cubic polynomial for fixed δ. -/
theorem correction_leak (hr : Ready n δ) (hδ : δ ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) :
    ‖defect n ((1-δ)*s)*(early hr hδ).X s‖ ≤ leak n*((12/δ+21)*(n:ℝ)^3) := by
  have hd := hδ.1
  exact (early_correction hr hδ hs).leakage (by positivity) hr.1 (prefix_mem hδ hs)

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
