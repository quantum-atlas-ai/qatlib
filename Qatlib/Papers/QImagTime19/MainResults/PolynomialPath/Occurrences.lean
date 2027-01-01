/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.PolynomialPath.Stability
public import Qatlib.Papers.QImagTime19.MainResults.ClusterReadout.Labels

@[expose] public section

/-!
# Count only the active positions of a cluster in a partial sweep
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.PolynomialPath

open Matrix Finset LocalSupport LocalFilter FilterScale LatticeSupport
open scoped ComplexConjugate Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution (index)
open Qatlib.Papers.QImagTime19.MainResults.FilterSupport (Op)
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence)
open Qatlib.Papers.QImagTime19.MainResults.WindowWork (retained)
open Qatlib.Papers.QImagTime19.MainResults.ClusterReadout (restrict)

variable {N m n h b L : ℕ} [NeZero m] {B : Finset (Fin m)} {H K : Fin m → Op N}
    {ψ : State (Bits N)} {τ δ β : ℝ}

/-- A term is active exactly when its singleton label lies in B. -/
def occurrences (B : Finset (Fin m)) (L : ℕ) :=
  retained (fun i : Fin m => {i}) B L

theorem count_zero (B : Finset (Fin m)) : occurrences B 0 = 0 := by
  simp [occurrences,retained]

theorem count_next (B : Finset (Fin m)) (L : ℕ) :
    occurrences B (L+1) = occurrences B L + if index m L ∈ B then 1 else 0 := by
  simp only [occurrences,WindowWork.retained_succ,singleton_subset_iff]

theorem count_bound (hL : L ≤ n*m) (hb : B.card ≤ h) :
    occurrences B L ≤ h*n := by
  let F (i : Fin m) : Finset (Fin m) := {i}
  have hf : Incidence F 1 := by
    intro j
    have hs : (univ.filter fun i => j ∈ F i) ⊆ {j} := by
      intro i hi
      exact mem_singleton.mpr (mem_singleton.mp (mem_filter.mp hi).2).symm
    exact (card_le_card hs).trans_eq (card_singleton _)
  have h' := WindowWork.retained_le (F := F) (fun i => singleton_nonempty _) hf hL B
  rw [mul_one] at h'
  exact h'.trans (Nat.mul_le_mul_right _ hb)

/-- Retain precisely the requested term positions of the supplied
numerical blocks, acting on the full register for the specification. -/
def selected (K : Fin m → Op N) (B : Finset (Fin m)) (t : ℕ) :=
  if index m t ∈ B then K (index m t) else 1

theorem valid (hH : ∀ i, ‖H i‖ ≤ 1) (ht : |τ| ≤ 1/2)
    (hK : ∀ i, ‖filterOp (H i) τ - K i‖ ≤ δ) (hd : δ ≤ 1/4) (B : Finset (Fin m)) :
    Regular (selected K B) := by
  intro t x hx
  rw [selected]
  split
  · exact (nonzero (hH _) ht hx (hK _) hd).1
  rw [act_one]
  exact norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)

end Qatlib.Papers.QImagTime19.MainResults.PolynomialPath
