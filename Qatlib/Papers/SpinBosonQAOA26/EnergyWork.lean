/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.SpinBosonQAOA26.MainResults.Definitions.SourceDefinitions
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Classical evaluation counts for the spin–boson energy

[SpinBosonQAOA26], Supplemental Section A, evaluates a two-sided path
sum with a binary spin at every one of 2p+1 positions. Sections D–E and
Algorithm 1 use p-site MPS updates and separate energy terms. This module
counts path contributions and scheduled SVD slots. The work estimate
uses the source cost of one bounded matrix SVD.

[Versioned source](https://arxiv.org/abs/2505.07929v2)
-/

@[expose] public section
namespace Qatlib.Papers.SpinBosonQAOA26

open scoped BigOperators
open Qatlib.Papers.SpinBosonQAOA26.MainResults.Definitions

/-- Enumerated contributions to a G-iteration entry, before merging duplicate values.
The multiplier includes the two selected spins and the previous G-matrix phase. -/
noncomputable def pathContributions (p : ℕ) (β : Fin p → ℝ)
    (multiplier : SpinConfig (2 * p + 1) → ℂ) : List ℂ :=
  (Finset.univ : Finset (SpinConfig (2 * p + 1))).toList.map
    (fun path => multiplier path * fTwoSided β path)

/-- The direct evaluator visits all two-sided spin paths, with exactly twice 4^p terms. -/
theorem direct_path_count (p : ℕ) (β : Fin p → ℝ)
    (multiplier : SpinConfig (2 * p + 1) → ℂ) :
    (pathContributions p β multiplier).length = 2 * 4 ^ p := by
  simp only [pathContributions, List.length_map, Finset.length_toList,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    pow_add, pow_mul]
  norm_num [Nat.mul_comm]

/-- The list evaluator sums precisely one source contribution per path. -/
theorem direct_path_sum (p : ℕ) (β : Fin p → ℝ)
    (multiplier : SpinConfig (2 * p + 1) → ℂ) :
    (pathContributions p β multiplier).sum =
      ∑ path, multiplier path * fTwoSided β path := by
  classical
  simp [pathContributions]

/-- A sitewise truncation schedule applies every layer to each requested energy-term state.
The table stores the per-slot classical work of the chosen bounded SVD routine. -/
def truncationWork (p : ℕ) (slotCost : Fin (p + 1) → Fin p → Fin p → ℕ) : ℕ :=
  ∑ term, ∑ layer, ∑ site, slotCost term layer site

/-- With a per-site cost c d χ³, the full serial MPS energy schedule has work at most
(p+1)p² times that cost. The lower p-index pads each state's shorter schedule with zeros. -/
theorem serial_truncation_cap (p d χ c : ℕ)
    (slotCost : Fin (p + 1) → Fin p → Fin p → ℕ)
    (cap : ∀ e l s, slotCost e l s ≤ c * d * χ ^ 3) :
    truncationWork p slotCost ≤ (p + 1) * p * p * (c * d * χ ^ 3) := by
  unfold truncationWork
  calc
    _ ≤ ∑ _ : Fin (p + 1), ∑ _ : Fin p, ∑ _ : Fin p, c * d * χ ^ 3 := by
      exact Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun l _ =>
        Finset.sum_le_sum fun s _ => cap e l s
    _ = _ := by simp [Nat.mul_assoc]

/-- Simultaneously processing energy terms leaves at most p sequential layers, each with p
sitewise slots in the longest branch. This is the parallel critical-path bound in Section E. -/
theorem parallel_truncation_cap (p d χ c : ℕ)
    (layerTime : Fin p → Fin p → ℕ)
    (cap : ∀ l s, layerTime l s ≤ c * d * χ ^ 3) :
    (∑ l, ∑ s, layerTime l s) ≤ p * p * (c * d * χ ^ 3) := by
  calc
    _ ≤ ∑ _ : Fin p, ∑ _ : Fin p, c * d * χ ^ 3 := by
      exact Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun s _ => cap l s
    _ = _ := by simp [Nat.mul_assoc]

end Qatlib.Papers.SpinBosonQAOA26
