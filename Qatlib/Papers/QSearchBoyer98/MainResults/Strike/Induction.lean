/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Strike.Run
public import Qatlib.Papers.QSearchBoyer98.MainResults.Strike.Price
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A simultaneous error and lookup bound for striking solutions
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Strike

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.AmplitudeSearch.InterruptMin
open Qatlib.Concepts.SearchStopping.UnknownCount


variable {q : ℝ} (hN : 0 < N) (hq : 0 < q)

include hN hq

/-- The charges for the current residual predicate pay for a false stop
and all searches before the next verified index. -/
theorem advance (A : Finset (Fin N)) (r : ℕ) (hr : A.card = r+1)
    {a b u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {F : Pay N}
    (h₀ : ∀ d, F none d ≤ b + u + a*d)
    (h₁ : ∀ i ∈ A, ∀ d, F (some i) d ≤
      b*loss q r + u + a*price N q r + a*d) :
    block A (budget N q) 4 F ≤
      b*loss q A.card + u + a*price N q A.card := by
  refine (affine A (budget N q) hN 4 ha h₀ h₁).trans ?_
  obtain ⟨he,hc⟩ := payments hN A hq r hr
  have hp := mul_nonneg (pow_nonneg (miss_nonneg A (budget N q) hN) 4)
    (add_nonneg (mul_nonneg hb (loss_nonneg q r)) (mul_nonneg ha (price_nonneg N q r)))
  norm_num only [Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left he hb,mul_le_mul_of_nonneg_left hc ha,hp]

/-- Backward induction on the deterministic horizon. For the algorithm
the horizon is N+1; only the proof tracks the residual cardinality. -/
theorem bound (A : Finset (Fin N)) (k : ℕ) {M : Finset (Fin N)}
    (hm : M ⊆ A) (hk : (A \ M).card < k)
    {a b u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {F : Reward N}
    (h : ∀ R, M ⊆ R → R ⊆ A → ∀ d, F R d ≤ (if R = A then 0 else b) + u + a*d) :
    walk A (budget N q) k M F ≤
      b*loss q (A \ M).card + u + a*price N q (A \ M).card := by
  induction k generalizing M F u with
  | zero => omega
  | succ k ih =>
    rw [walk]
    by_cases hz : A \ M = ∅
    · have he := Finset.Subset.antisymm hm (Finset.sdiff_eq_empty_iff_subset.mp hz)
      subst M
      rw [Finset.sdiff_self,last _ _ hN]
      have hv := h A (Finset.Subset.refl _) (Finset.Subset.refl _) (4 * budget N q)
      simp only [ite_true,zero_add,Nat.cast_mul,Nat.cast_ofNat] at hv
      simpa only [Finset.card_empty,loss,price,Nat.cast_zero,Real.sqrt_zero,
        zero_div,mul_zero,zero_add,add_zero] using hv
    have hp : 0 < (A \ M).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hz)
    let r := (A \ M).card - 1
    have hr : (A \ M).card = r+1 := by unfold r;omega
    refine advance hN hq (A \ M) r hr ha hb ?_ ?_
    · intro d
      refine (h M (Finset.Subset.refl _) hm d).trans ?_
      split <;> linarith only [hb]
    · intro i hi d
      have hs : insert i M ⊆ A := Finset.insert_subset (Finset.mem_sdiff.mp hi).1 hm
      have he := (fresh hi).2.2
      have hc : (A \ insert i M).card = r := by omega
      have hv := ih hs (by omega) (u := u+a*d) (F := fun R m => F R (d+m)) (by
        intro R hR hs' m
        have hl := h R (Finset.Subset.trans (Finset.subset_insert _ _) hR) hs' (d+m)
        rw [Nat.cast_add] at hl
        linarith only [hl])
      rw [hc] at hv
      exact hv.trans_eq (by ring)

end Qatlib.Papers.QSearchBoyer98.MainResults.Strike
