/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Cavity.Expansion
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Removing the constant part of the upper-level field

The interaction with every remaining vertex is the same for two
paired upper-level paths. Only the difference of the external fields
survives. This identity holds at finite population.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Cavity


variable {A : Type} {H S : Finset A} {K : A → A → ℂ}
    {σ : A → A}

/-- A sign-reversing involution cancels the sum even for complex weights. -/
theorem cancel (hi : Function.Involutive σ) (ht : ∀ x ∈ H, σ x ∈ H)
    (g : A → ℂ) (hg : ∀ x ∈ H, g (σ x) = -g x) :
    ∑ x ∈ H, g x = 0 := by
  have he : ∑ x ∈ H, g x = ∑ x ∈ H, -g x := by
    symm
    refine Finset.sum_bij (fun x _ => σ x) ht ?_ ?_ ?_
    · exact fun _ _ _ _ h => hi.injective h
    · exact fun x hx => ⟨σ x,ht x hx,hi x⟩
    · exact fun x hx => (hg x hx).symm
  rw [Finset.sum_neg_distrib] at he
  exact neg_eq_self.mp he.symm

/-- Pair cancellation applies at every vertex simultaneously. The two
fields agree outside H and have the same paired sums inside H. -/
theorem erase [DecidableEq A] (hs : ∀ x y, K x y = K y x)
    (hi : Function.Involutive σ) (ht : ∀ x ∈ H, σ x ∈ H)
    (hk : ∀ x ∈ H, ∀ y ∈ H ∪ S, K (σ x) y = K x y)
    (hd : Disjoint H S) (m : ℕ) {u v : A → ℂ}
    (h : ∀ x ∈ H, u (σ x) - v (σ x) = -(u x - v x)) (l : ∀ x ∈ S, u x = v x) :
    partition K (H ∪ S) m u = partition K (H ∪ S) m v := by
  induction m generalizing u v with
  | zero => rfl
  | succ m ih =>
    let z (x : A) := partition K (H ∪ S) m (attach K x v)
    have step (x : A) (hx : x ∈ H ∪ S) : partition K (H ∪ S) m (attach K x u) = z x := by
      apply ih
      · intro a ha
        simp only [attach,← sub_mul,hs x (σ a),hs x a,hk a ha x hx,h a ha,neg_mul]
      · exact fun a ha => by rw [attach,attach,l a ha]
    have same (x : A) (hx : x ∈ H) : z (σ x) = z x := by
      exact partition_congr K _ _ (fun y hy => by rw [attach,attach,hk x hx y hy])
    rw [partition,partition]
    refine Eq.trans (Finset.sum_congr rfl (fun x hx => congrArg (u x * ·) (step x hx))) ?_
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib,Finset.sum_union hd]
    have hh : ∑ x ∈ H, (u x * z x - v x * z x) = 0 := by
      refine cancel hi ht _ fun x hx => ?_
      rw [← sub_mul,← sub_mul,same x hx,h x hx,neg_mul]
    change ∑ x ∈ H, (u x * z x - v x * z x) + ∑ x ∈ S, (u x * z x - v x * z x) = 0
    rw [hh,zero_add]
    exact Finset.sum_eq_zero fun x hx => by rw [l x hx,sub_self]

end Qatlib.Papers.QAOADepthCut22.MainResults.Cavity
