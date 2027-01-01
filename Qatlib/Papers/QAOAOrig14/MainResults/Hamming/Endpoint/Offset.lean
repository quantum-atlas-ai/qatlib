/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Witness
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Levels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A one-sided bound from the terminal diagonal entry
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow Trap
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n w : ℕ} {s δ : ℝ}

/-- Constant diagonal of the transverse Hamiltonian. -/
def fieldCost (n : ℕ) := (Nat.choose (n-1) 2:ℝ)*((n:ℝ)/2)

/-- Diagonal entry shared by both endpoint layers. -/
def tied (n : ℕ) (s : ℝ) := (1-s)*fieldCost n+s*baseCost n

/-- Field and cost scales bounded in the same finite units. -/
theorem scales (hn : 10000 ≤ n) :
    0 ≤ fieldCost n ∧ fieldCost n ≤ (n:ℝ)^3 ∧
    0 ≤ baseCost n ∧ baseCost n ≤ (n:ℝ)^3 := by
  have hw := (width_range hn (show (0:ℝ) ≤ 1 by norm_num)).2
  rw [width,sub_zero,one_mul,one_mul] at hw
  have hp : 0 ≤ (n:ℝ)^3 := by positivity
  unfold fieldCost baseCost
  refine ⟨by positivity,?_,?_,?_⟩
  · linarith only [hp,mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) n)]
  · linarith only [(cost_last hn).1,hp]
  · linarith only [(cost_last hn).2,hp]

/-- The ground energy cannot exceed either tied diagonal. -/
theorem energy_tied (hn : 10000 ≤ n) (s : ℝ) :
    groundEnergy (aux n s) ≤ tied n s := by
  let i := Fin.last n
  let v : Fin (n+1) → ℝ := Pi.single i 1
  have hv : ∑ j, v j^2 = 1 := by simp [v,Pi.single_apply]
  refine (ground_compare (well_self n s) v hv).trans_eq ?_
  have hp := (right_trial (by omega : 1 ≤ n)).2.2
  have hd : mean v (well n s) = well n s i i := by
    simp [mean,v,Pi.single_apply,mulVec,dotProduct]
  rw [hd,well_eq,Matrix.add_apply,Matrix.smul_apply,Matrix.diagonal_apply_eq,physical_entry]
  simp [i,hp,onsite,tied,fieldCost,baseCost,mul_assoc]

/-- The cost contribution alone gives a lower bound. -/
theorem energy_site (hn : 10000 ≤ n) (hs : s ∈ Ico (0:ℝ) 1) :
    s*baseCost n ≤ groundEnergy (aux n s) := by
  obtain ⟨x,_,_,hx,he,_⟩ := witness hn hs.2
  have hm : baseCost n ≤ mean x (rightCost n) := by
    rw [rightCost,mean_diag]
    have hc : ∑ i, x i^2*baseCost n = baseCost n := by rw [← sum_mul,hx,one_mul]
    refine hc.ge.trans (sum_le_sum fun i _ => ?_)
    exact mul_le_mul_of_nonneg_left (site_min hn (by omega : i.val ≤ n)) (sq_nonneg _)
  have hu := (start_range (by omega : 4 ≤ n) x hx).1
  have hg : mean x (well n s) = groundEnergy (aux n s) := mean_of_eigen he hx
  rw [← hg,well,mean_add,mean_smul,mean_smul]
  exact (mul_le_mul_of_nonneg_left hm hs.1).trans
    (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hs.2.le) hu))

/-- A uniform energy displacement estimate all the way up to the double eigenvalue. -/
theorem drift (hn : 10000 ≤ n) (hs : s ∈ Ico (0:ℝ) 1) :
    |groundEnergy (aux n s)-baseCost n| ≤ (1-s)*(n:ℝ)^3 := by
  have ht := sub_nonneg.mpr hs.2.le
  obtain ⟨_,hf,hb,hc⟩ := scales hn
  have he := energy_tied hn s
  unfold tied at he
  apply abs_le.mpr
  constructor
  · linarith only [energy_site hn hs,mul_le_mul_of_nonneg_left hc ht]
  · linarith only [he,mul_nonneg ht hb,mul_le_mul_of_nonneg_left hf ht]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
