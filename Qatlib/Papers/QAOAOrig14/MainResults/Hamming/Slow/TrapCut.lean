/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The physical cut and the initial state
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {s δ : ℝ}


/-- Indicator of the physical layers strictly to the right of
the barrier cut. -/
def retain (n : ℕ) (i : Fin (n+1)) : ℝ := if cut n < i.val then 1 else 0

/-- Orthogonal projection onto those layers. -/
def side (n : ℕ) : Op n := lift (diagonal (retain n))

/-- Exact action of the right-side projection on a layer. -/
theorem side_apply (v : Sector n) (i : Fin (n+1)) :
    side n v i = if cut n < i.val then v i else 0 := by
  rw [side,Trap.diagonal_apply,retain]
  split <;> simp

/-- The cut projection is self-adjoint. -/
theorem side_self (n : ℕ) : IsSelfAdjoint (side n) :=
  lift_self (Matrix.isHermitian_diagonal _)

/-- The cut projection does not increase the Hilbert norm. -/
theorem side_bound (n : ℕ) : ‖side n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  refine sum_le_sum fun i _ => ?_
  rw [side_apply]
  split
  · exact le_rfl
  · simp

/-- Initial mass on the discarded side is small by the exact
second moment. This estimate covers both parities. -/
theorem initial_side (hn : 0 < n) :
    ‖side n (QuantumSpike.initial n)-QuantumSpike.initial n‖^2 ≤ 400/(n:ℝ) := by
  let v := QuantumSpike.base n (1/2)
  let u := QuantumSpike.initial n
  have hp : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have hc := uncertainty hp v
  have hz : kinetic (1/2) v = 0 := kinetic_zero hp _
  have hn' : (∑ i, v i^2) = 1 := (QuantumSpike.initial_mode n).1
  rw [hz,hn',mul_zero,zero_add,mul_one] at hc
  have h (i : Fin (n+1)) :
      (n:ℝ)^2*‖(side n u-u) i‖^2 ≤ 800*(((i.val:ℝ)-n*(1/2:ℝ))^2*v i^2) := by
    rw [PiLp.sub_apply,side_apply]
    split
    · rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
      positivity
    · rename_i h
      have hb : (80:ℝ)*i.val ≤ 37*n := by
        unfold cut at h
        exact_mod_cast (show 80*i.val ≤ 37*n by omega)
      have hd : 3*(n:ℝ) ≤ 80*(n*(1/2:ℝ)-i.val) := by linarith
      have he : (n:ℝ)^2 ≤ 800*((i.val:ℝ)-n*(1/2:ℝ))^2 := by
        linarith only [pow_le_pow_left₀ (by positivity) hd 2,sq_nonneg (n:ℝ)]
      rw [zero_sub,norm_neg]
      change (n:ℝ)^2*‖(v i:ℂ)‖^2 ≤ _
      rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,← mul_assoc]
      exact mul_le_mul_of_nonneg_right he (sq_nonneg _)
  have he := sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [← mul_sum,← mul_sum,← EuclideanSpace.norm_sq_eq] at he
  have hpos : 0 < (n:ℝ) := by positivity
  apply (le_div_iff₀ hpos).mpr
  apply le_of_mul_le_mul_left _ hpos
  change (n:ℝ)*(‖side n u-u‖^2*n) ≤ _
  linarith only [he,hc]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
