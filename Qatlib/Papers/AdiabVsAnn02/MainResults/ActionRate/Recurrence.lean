/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Coefficients
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact equations including the two endpoints
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}

private theorem lower (hi : i ≤ n) (x : ℕ → ℝ) :
    ((upper n)ᵀ *ᵥ clip n x) ⟨i,by omega⟩ =
      if i = 0 then 0 else 1/2*edge n (i-1)*x (i-1) := by
  unfold mulVec dotProduct
  by_cases h : i = 0
  · simp [h,upper]
  rw [sum_eq_single_of_mem (⟨i-1,by omega⟩ : Fin (n+1)) (mem_univ _)]
  · simp [upper,h,Nat.sub_add_cancel (by omega : 1 ≤ i),clip]
  · intro j _ hj
    have he : j.val+1 ≠ i := fun e => hj (Fin.ext (by dsimp; omega))
    simp [upper,he]

private theorem upper_step (hi : i ≤ n) (x : ℕ → ℝ) :
    (upper n *ᵥ clip n x) ⟨i,by omega⟩ = 1/2*edge n i*x (i+1) := by
  rcases hi.eq_or_lt with hh|hh
  · subst i
    simp [upper_apply,edge]
  rw [upper_apply,dite_eq_left hh]
  rfl

/-- Exact three-term equation with zero external edge coefficients at the endpoints. -/
theorem Mode.row (h : Mode q n s x) (hi : i ≤ n) :
    excess q n i s x*x i = prevBond n i s*x (i-1)+nextBond n i s*x (i+1) := by
  have he := congrFun h.eigen (⟨i,by omega⟩ : Fin (n+1))
  have hg : (Tunneling.onsite q n i s-mean (clip n x) (symH q n s))*x i =
      field n s*(spinSx n *ᵥ clip n x) ⟨i,by omega⟩ := by
    generalize hm : mean (clip n x) (symH q n s) = b at he ⊢
    simp only [symH,spinH0,unitDriver,symHP,add_mulVec,smul_mulVec,sub_mulVec,
      one_mulVec,mulVec_diagonal,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at he
    unfold Tunneling.onsite field
    change _*(_*(_*x i-(spinSx n *ᵥ clip n x) _))+s*(_*x i) = b*x i at he
    linarith only [he]
  rw [spin_split,add_mulVec,Pi.add_apply,lower hi,upper_step hi] at hg
  rw [excess,E,← mul_sub,mul_assoc,hg,prevBond]
  unfold nextBond hopping field
  split <;> ring

/-- A local maximum of a positive mode has no larger diagonal excess
than the sum of its two edge coefficients. -/
theorem Mode.peak (h : Mode q n s x) (hi : i ≤ n) (hl : x (i-1) ≤ x i)
    (hr : i < n → x (i+1) ≤ x i) :
    excess q n i s x ≤ prevBond n i s+nextBond n i s := by
  apply le_of_mul_le_mul_right _ (h.pos hi)
  rw [h.row hi,add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left hl (prev_nonneg _ _ h.time.2.le)) ?_
  rcases hi.eq_or_lt with e|e
  · rw [e,next_last,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (hr e) (next_nonneg _ _ h.time.2.le)

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
