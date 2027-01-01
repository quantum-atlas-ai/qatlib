/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapTerminal
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapLevels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Converting the low-energy norm to a squared displacement estimate
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {s δ : ℝ}


private theorem fourth {u v a : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (he : v ≤ u+a) : v^4 ≤ u^4+4*a := by
  rcases le_total v u with h|h
  · exact (pow_le_pow_left₀ hv.1 h 4).trans (le_add_of_nonneg_right (by positivity))
  have h₁ : v+u ≤ 2 := by linarith [hu.2,hv.2]
  have h₂ : v^2+u^2 ≤ 2 := by
    linarith only [pow_le_pow_left₀ hv.1 hv.2 2,pow_le_pow_left₀ hu.1 hu.2 2]
  have h₃ : (v+u)*(v^2+u^2) ≤ 4 :=
    (mul_le_mul h₁ h₂ (by positivity) (by norm_num)).trans_eq (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr h),he]

private theorem power_deviation {r u : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) (hn : 0 < n)
    (he : u ≤ 1/240*(1-r)+1/(2*(n:ℝ))) :
    (u^2)^2 ≤ peak^2*(1-r)+2/n := by
  have ht : 1/240*(1-r) ∈ Icc (0:ℝ) 1 := by
    constructor <;> linarith only [hr.1,hr.2]
  have h := fourth ht hu (by positivity) he
  have h₀ := sub_nonneg.mpr hr.2
  have h₁ : 1-r ≤ 1 := sub_le_self _ hr.1
  have h₂ : (1-r)^4 ≤ 1-r := by
    rw [pow_succ]
    exact mul_le_of_le_one_left h₀ (pow_le_one₀ h₀ h₁)
  have h₃ : 4*(1/(2*(n:ℝ))) = 2/n := by field_simp;norm_num
  rw [mul_pow,h₃] at h
  unfold peak
  linarith only [h,h₂]

/-- On every retained layer, a displacement from the all-ones
density lowers the square of the measured signal, with an explicit
uniform correction for finite n. -/
theorem layer_bound (hn : 10000 ≤ n) (i : Fin (n+1)) (hi : cut n < i.val) :
    scalarWindow n (cost13 3 n i.val+penalty n i.val)^2 ≤
      peak^2*(1-deviation n i.val)+2/n := by
  let x := cost13 3 n i.val+penalty n i.val
  have hp : 0 < n := by omega
  have hw : i.val ≤ n := by omega
  have hr := deviation_range hp hw
  have hx : 0 ≤ stretch n*x :=
    mul_nonneg (by unfold stretch;positivity) (site_range (by omega) i).1
  have hu : max (1/40-stretch n*x) 0 ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_right _ _,max_le (by linarith) zero_le_one⟩
  refine power_deviation hr hu hp (max_le ?_ ?_)
  · rw [sub_le_comm,stretch,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    have he : 1/(2*(n:ℝ))*(8*(n:ℝ)^3) = 4*(n:ℝ)^2 := by field_simp;norm_num
    have hh : (n:ℝ)^3*(1/6+deviation n i.val/3)-(n:ℝ)^2 ≤ x := right_cost hn hw hi
    linarith only [he,hh,sq_nonneg (n:ℝ),
      mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3) hr.1]
  · exact add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hr.2)) (by positivity)

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
