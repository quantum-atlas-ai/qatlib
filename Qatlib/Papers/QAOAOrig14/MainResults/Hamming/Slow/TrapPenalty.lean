/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapCurvature
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeBinomial
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SymmetricBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The auxiliary penalty and its binomial expectation
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent QuantumSpike
open Finset Real Set
variable {n w : ℕ} {p : ℝ}

/-- Number of ordered choices of the two remaining bits in a triple. -/
def pairs (n : ℕ) := ((n:ℝ)-1)*((n:ℝ)-2)

/-- Raise only the left side of the comparison problem. The
Hamiltonian used for the actual computation has no such penalty. -/
def penalty (n w : ℕ) : ℝ := if 7*w ≤ 3*n then (n:ℝ)^3 else 0

/-- Exact remainder after taking out the coherent mean and the
linear term matched to the transverse field. -/
def residual (n : ℕ) (p : ℝ) (w : ℕ) :=
  cost13 3 n w - (n:ℝ)*pairs n/8*gSym 3 p + pairs n*fall p*(w-n*p)

/-- The additional penalty lies between zero and the cube of the size. -/
theorem penalty_bounds (n w : ℕ) : 0 ≤ penalty n w ∧ penalty n w ≤ (n:ℝ)^3 := by
  unfold penalty
  split <;> constructor <;> first | exact le_rfl | positivity

/-- The exact cubic remainder averages to zero at its matched bias. -/
theorem residual_mean (n : ℕ) (p : ℝ) : average n p (residual n p) = 0 := by
  have h (w : ℕ) : mass n p w * residual n p w = mass n p w * cost13 3 n w -
      ((n:ℝ)*pairs n/8*gSym 3 p)*mass n p w +
      pairs n*fall p*(mass n p w*w - (n:ℝ)*p*mass n p w) := by
    unfold residual
    ring
  simp only [average,h,sum_add_distrib,sum_sub_distrib,← mul_sum,total,first,cost_average,
    Nat.cast_ofNat,pairs]
  ring

private theorem tilted (n : ℕ) (p : ℝ) :
    average n p (Annealing.tilt n) = (17/16*(p*(7/8)+(1-p)))^n := by
  rw [average,mul_pow,add_pow,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [Annealing.tilt,mass,mul_pow p]
  ring

/-- The coherent trial pays an exponentially small penalty,
uniformly over the whole right half of the bias interval. -/
theorem penalty_mean (hp : p ∈ Ico (1/2:ℝ) 1) (n : ℕ) :
    average n p (penalty n) ≤ (n:ℝ)^3*(255/256:ℝ)^n := by
  have h₀ : p ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hp.1],hp.2⟩
  have hu : average n p (Annealing.tilt n) ≤ (255/256:ℝ)^n := by
    rw [tilted]
    exact pow_le_pow_left₀ (by linarith [hp.2]) (by linarith [hp.1]) _
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (n:ℝ)^3))
  rw [average,average,mul_sum]
  refine sum_le_sum fun w hw => ?_
  have hm := mass_pos h₀ (Nat.le_of_lt_succ (mem_range.mp hw))
  rw [penalty,mul_left_comm]
  split
  · rename_i h
    linarith only [mul_le_mul_of_nonneg_left (Annealing.tilt_low h)
      (by positivity : 0 ≤ mass n p w*(n:ℝ)^3)]
  · rw [mul_zero]
    exact mul_nonneg hm.le (mul_nonneg (by positivity) (Annealing.tilt_pos _ _).le)

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
