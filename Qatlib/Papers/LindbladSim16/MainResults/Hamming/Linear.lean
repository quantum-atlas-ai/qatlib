/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Hamming.Tree

@[expose] public section

/-!
# Linear cost for Hamming weights of arbitrary sublists
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Hamming

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Wires (Net Signals)
open Qatlib.Papers.LindbladSim16.MainResults.Boolean (Digits Has Constants available)

variable {I J K : Type} {d n k b : ℕ} {A B : Signals I}
  {x y : I → ℕ} {p : I → Bool}

/-- Round up to the next full tree, never paying for padding past
twice the actual group size. Empty groups need no binary cells. -/
theorem linear (hc : Constants A) (S : Finset J) (z : J → I → Bool)
    (hs : S.card ≤ 2^d) (hz : ∀ j ∈ S, z j ∈ A) :
    ∃ B, Net A B (24*S.card) ∧ Digits B (d+1) (weight S z) := by
  have hh : ∃ k, S.card ≤ 2^k := ⟨d,hs⟩
  let h := Nat.find hh
  have he : h ≤ d := Nat.find_min' hh hs
  have hn : cost h ≤ 24*S.card := by
    cases e : h with
    | zero => simp [cost]
    | succ k =>
      have hk : ¬ S.card ≤ 2^k := Nat.find_min hh (show k < h by omega)
      have h₀ := cost_eq (k+1)
      rw [pow_succ] at h₀
      omega
  obtain ⟨B,hB,hb⟩ := tree hc S z (show S.card ≤ 2^h from Nat.find_spec hh) hz
  refine ⟨_,hB.keep.increase hn,?_⟩
  exact extend (hc.mono Set.subset_union_left) (weaken hb Set.subset_union_right) (by omega)

/-- Charge each disjoint subproblem at its own price before summing. -/
theorem combine [Fintype J] (f : J → Signals I) (c : J → ℕ)
    (h : ∀ j, Net A (f j) (c j)) : Net A (⋃ j, f j) (∑ j, c j) := by
  classical
  suffices hx : ∀ S : Finset J, Net A (⋃ j ∈ S, f j) (∑ j ∈ S, c j) by
    simpa using hx Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp; exact Net.subset (Set.empty_subset _)
  | @insert j S hj ih =>
    rw [Finset.sum_insert hj]
    have he : (⋃ i ∈ insert j S, f i) = f j ∪ ⋃ i ∈ S, f i := by
      ext p
      simp
    rw [he]
    exact (h j).both ih

end Qatlib.Papers.LindbladSim16.MainResults.Hamming
