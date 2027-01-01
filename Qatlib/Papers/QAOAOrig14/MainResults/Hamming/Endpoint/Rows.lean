/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Remote
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ChainRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Boundary-inclusive row sums and signs on the adjacent layers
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

/-- Distance at most one in the Hamming chain, including the two ends. -/
def near (i j : Fin (n+1)) : Prop := i.val ≤ j.val+1 ∧ j.val ≤ i.val+1

/-- Off-diagonal entries are nonpositive even in the penalized region. -/
theorem well_off (n : ℕ) (hs : s ≤ 1) : OffNonpos (well n s) := by
  intro i j h
  rw [well_eq,Matrix.add_apply,Matrix.smul_apply,Matrix.diagonal_apply_ne _ h,smul_zero,
    add_zero]
  exact symmetric_off 3 n hs i j h

/-- Entries outside the immediate chain neighborhood vanish. -/
theorem far_zero {i j : Fin (n+1)} (h : ¬near i j) (s : ℝ) : well n s i j = 0 := by
  unfold near at h
  have h₁ : i ≠ j := by omega
  have h₂ : ¬i.val+1=j.val := by omega
  have h₃ : ¬j.val+1=i.val := by omega
  simp [well_eq,physical_entry,h₁,h₂,h₃]

/-- A common lower bound on the magnitude of every edge. -/
theorem coupling_floor (hn : 10000 ≤ n) (hs : s ≤ 1) (i : Fin n) :
    (1-s)/2 ≤ -well n s i.castSucc i.succ := by
  have ha : i.castSucc ≠ i.succ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have hc : 0 ≤ width n s := by linarith only [(width_range hn hs).1,hs]
  have hd := mul_le_mul_of_nonneg_left (edge_range i.isLt).1 hc
  rw [well_eq,Matrix.add_apply,Matrix.smul_apply,Matrix.diagonal_apply_ne _ ha,smul_zero,
    add_zero,adjacent,hopping]
  have ht := (width_range hn hs).1
  unfold width at hd ht
  linarith only [hd,ht]

/-- The upper coupling in a row, with no contribution at the last weight. -/
private theorem sum_next (s : ℝ) (i : Fin (n+1)) :
    (∑ j : Fin (n+1), if i.val+1=j.val then hopping n i.val s else 0) =
      width n s * edge n i.val := by
  by_cases h : i.val < n
  · let k : Fin (n+1) := ⟨i.val+1,by omega⟩
    have he (j : Fin (n+1)) : i.val+1=j.val ↔ k=j := by rw [Fin.ext_iff]
    simp only [he,sum_ite_eq,ite_eq_left (Finset.mem_univ _),hopping,width]
    ring
  have he (j : Fin (n+1)) : ¬i.val+1=j.val := by omega
  simp only [ite_eq_right (he _),sum_const_zero]
  simp [show i.val=n by omega,edge]

/-- The lower coupling in a row, with no contribution at weight zero. -/
private theorem sum_prev (s : ℝ) (i : Fin (n+1)) :
    (∑ j : Fin (n+1), if j.val+1=i.val then hopping n j.val s else 0) =
      width n s * lower n i.val := by
  by_cases h : 1 ≤ i.val
  · let k : Fin (n+1) := ⟨i.val-1,by omega⟩
    have he (j : Fin (n+1)) : j.val+1=i.val ↔ j=k := by
      rw [Fin.ext_iff]
      dsimp [k]
      omega
    simp only [he,sum_ite_eq',ite_eq_left (Finset.mem_univ _),hopping,width,lower_prev n h,k]
    ring
  have he (j : Fin (n+1)) : ¬j.val+1=i.val := by omega
  simp only [ite_eq_right (he _),sum_const_zero]
  simp [show i.val=0 by omega,lower]

/-- The effective potential is the exact row sum at every weight. -/
theorem row_floor (s : ℝ) (i : Fin (n+1)) :
    ∑ j, well n s i j = floorEnergy n i.val s := by
  simp only [well_eq,Matrix.add_apply,physical_entry,Matrix.smul_apply,smul_eq_mul,
    Matrix.diagonal_apply,sum_add_distrib,sum_sub_distrib,sum_next,sum_prev,sum_ite_eq,
    ite_eq_left (Finset.mem_univ _),← mul_sum,floorEnergy,spanEdge]
  ring

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
