/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Boundary.Twist
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal.CostLayer
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal.Inversion
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Optimum
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Support on optimal cuts of an odd ring

An odd ring has a missed edge on every string. If the corresponding
signed-shift Fourier data vanish away from frequency zero, a single
prefix flip moves that missed edge to the wrap and leaves all other
rewards satisfied.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Boundary

open Signed Signal
open Qatlib.Papers.QAOADepthCut22.MainResults.Hyper (spin)

variable {n : ℕ}

/-- Nonconstant Fourier components of the loss data vanish. -/
def oddFiltered (ψ : Ket n) :=
  ∀ x, ∀ k : Site n, k ≠ 0 → ∑ j, weight k j * difference j ψ x = 0

/-- A prefix flip is an involution on the physical label space. -/
theorem twice (j : Site n) (x : Site n → Bool) :
    flip (mask j) (flip (mask j) x) = x := by
  funext i
  cases h : mask j i <;> simp [flip,h]

private theorem detected {i : Site n} {ψ : Ket n} {x : Site n → Bool}
    (h : difference i ψ x ≠ 0) : reward (Fin.last (n+2)) i x = 1 := by
  let y := flip (mask i) x
  have hs : y i = y (i+1) := by
    by_contra hne
    have he : (spin (y i):ℂ) + spin (y (i+1)) = 0 := by
      cases hu : y i <;> cases hv : y (i+1) <;> simp_all [spin]
    apply h
    change -((spin (y i):ℂ) + spin (y (i+1))) * ψ y = 0
    rw [he,neg_zero,zero_mul]
  have ht := congrFun (move_reward i i) y
  rw [Function.comp_apply,show flip (mask i) y = x from twice i x] at ht
  rw [ht,reward_eq,ite_eq_left (by simp [hs])]

/-- Every nonzero amplitude satisfies all but one ordinary cut clause. -/
theorem odd_support (hn : Odd (n+3)) {ψ : Ket n} (hψ : oddFiltered ψ)
    {y : Site n → Bool} (hy : ψ y ≠ 0) : plain n y = ((n+2:ℕ):ℝ) := by
  obtain ⟨j,hj⟩ := odd_obstruction hn y
  let x := flip (mask j) y
  have hne : difference j ψ x ≠ 0 := by
    simp only [difference,x,twice,hj]
    apply mul_ne_zero _ hy
    cases y (j+1) <;> norm_num [spin]
  have he (i : Site n) : y i = y (i+1) ↔ i = j := by
    have hi : difference i ψ x ≠ 0 := fun h =>
      hne (simultaneous (fun l => difference l ψ x) (hψ x) (i := i) h j)
    have hr : reward j i y = 1 := (congrFun (move_reward j i) y).symm.trans (detected hi)
    rw [reward_eq] at hr
    split at hr
    · assumption
    · norm_num at hr
  unfold plain
  rw [cut_card]
  have hf : (Finset.univ.filter fun i => y i ≠ y (i+1)) = Finset.univ.erase j := by
    ext i
    simp [he,ne_eq]
  rw [hf,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
  rfl

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Boundary
