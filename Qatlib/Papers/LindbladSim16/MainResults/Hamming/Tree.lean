/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Hamming.Adder

@[expose] public section

/-!
# Exact Hamming weights by a balanced binary tree
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Hamming

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Wires (Net Signals)
open Qatlib.Papers.LindbladSim16.MainResults.Boolean (Digits Has Constants available)

variable {I J K : Type} {d n k b : ℕ} {A B : Signals I}
  {x y : I → ℕ} {p : I → Bool}

/-- Little-endian digit positions are freely extended by a known zero. -/
theorem extend (hc : Constants A) (h : Digits A d x) (hd : d ≤ n) : Digits A n x := by
  have hp : 2^d ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) hd
  refine ⟨fun i => lt_of_lt_of_le (h.1 i) hp,fun j _ => ?_⟩
  by_cases hj : j < d
  · exact h.2 j hj
  · have he : (fun i => (x i).testBit j) = fun _ => false := by
      funext i
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (h.1 i)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [he]
    exact hc false

/-- Cost of a complete binary tree with 2^d leaves. -/
def cost : ℕ → ℕ
  | 0 => 0
  | d+1 => cost d+cost d+6*(d+1)

theorem cost_eq (d : ℕ) : cost d + 6*(d+2) = 12*2^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [cost,pow_succ]
    omega

/-- The weight of the selected input wires. -/
def weight (S : Finset J) (z : J → I → Bool) (i : I) :=
  ∑ j ∈ S, (z j i).toNat

private theorem singleton (hc : Constants A) (S : Finset J) (z : J → I → Bool)
    (hs : S.card ≤ 1) (hz : ∀ j ∈ S, z j ∈ A) : Digits A 1 (weight S z) := by
  rcases Nat.eq_zero_or_pos S.card with he|he
  · rw [Finset.card_eq_zero.mp he]
    refine ⟨by simp [weight],fun j _ => ?_⟩
    simpa [weight] using hc false
  · obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
    refine ⟨fun i => ?_,fun q hq => ?_⟩
    · simp only [weight,Finset.sum_singleton]
      cases z j i <;> decide
    · have he : (fun i => (weight {j} z i).testBit q) = z j := by
        funext i
        rw [show q=0 by omega,weight,Finset.sum_singleton]
        cases z j i <;> decide
      rw [he]
      exact hz j (Finset.mem_singleton_self _)

theorem tree (hc : Constants A) (S : Finset J) (z : J → I → Bool)
    (hs : S.card ≤ 2^d) (hz : ∀ j ∈ S, z j ∈ A) :
    ∃ B, Net A B (cost d) ∧ Digits B (d+1) (weight S z) := by
  classical
  induction d generalizing S with
  | zero => exact ⟨A,Net.subset Set.Subset.rfl,singleton hc S z hs hz⟩
  | succ d ih =>
    rw [pow_succ] at hs
    obtain ⟨T,hT,hcT⟩ := Finset.exists_subset_card_eq
      (show min (2^d) S.card ≤ S.card from min_le_right _ _)
    have hcD : (S \ T).card ≤ 2^d := by
      rw [Finset.card_sdiff_of_subset hT,hcT]
      omega
    obtain ⟨X,hX,hx⟩ := ih (S \ T) hcD (fun j hj => hz j (Finset.mem_sdiff.mp hj).1)
    obtain ⟨Y,hY,hy⟩ := ih T (by omega) (fun j hj => hz j (hT hj))
    let D := A ∪ (X ∪ Y)
    have hx' : Digits D (d+1) (weight (S \ T) z) := weaken hx (fun _ h => .inr (.inl h))
    have hy' : Digits D (d+1) (weight T z) := weaken hy (fun _ h => .inr (.inr h))
    have h₀ : (fun _ => false) ∈ D := .inl (hc false)
    obtain ⟨B,hB,hb⟩ := add hx' hy' h₀
    refine ⟨B,(hX.both hY).chain hB,?_⟩
    have he : (fun i => weight (S \ T) z i + weight T z i + false.toNat) = weight S z :=
      funext fun i => Finset.sum_sdiff hT
    rw [he] at hb
    exact hb

end Qatlib.Papers.LindbladSim16.MainResults.Hamming
