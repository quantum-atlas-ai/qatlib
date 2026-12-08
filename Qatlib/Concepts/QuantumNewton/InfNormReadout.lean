/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Coordinate readout and sparse Newton updates

The update of [Xue, Wu and Guo, Eqs. (21)–(22)](https://arxiv.org/abs/2109.08470v1)
rescales a sampled direction before changing the stored iterate. This module
separates coordinate readout error from scale error, and uses a finite sample
tape to track the coordinates and rows that may change. The row-count bound
uses reverse dependency fan-out. Readout accuracy is an input from tomography.
-/

@[expose] public section

namespace Qatlib.Concepts.QuantumNewton

variable {I R : Type*}

/-- The recorded direction is zero off the distinct labels in the sample tape. -/
def sampledDirection [DecidableEq I] (tape : List I) (reported : I → ℝ) : I → ℝ :=
  fun i => if i ∈ tape.toFinset then reported i else 0

/-- Rescale the sampled direction and add it to the stored iterate. -/
def readoutUpdate [DecidableEq I] (tape : List I) (x reported : I → ℝ) (scale : ℝ) : I → ℝ :=
  fun i => x i + scale * sampledDirection tape reported i

/-- A coordinatewise readout error and a scale error contribute separately to the update. -/
theorem readout_update_coordinate_error [DecidableEq I] (tape : List I)
    (x reported direction : I → ℝ) (exactScale estimatedScale ε : ℝ)
    (i : I) (herr : |sampledDirection tape reported i - direction i| ≤ ε) :
    |readoutUpdate tape x reported estimatedScale i - (x i + exactScale * direction i)| ≤
      |estimatedScale| * ε + |estimatedScale - exactScale| * |direction i| := by
  have hsplit :
      readoutUpdate tape x reported estimatedScale i - (x i + exactScale * direction i) =
        estimatedScale * (sampledDirection tape reported i - direction i) +
          (estimatedScale - exactScale) * direction i := by
    unfold readoutUpdate
    ring
  rw [hsplit]
  calc
    _ ≤ |estimatedScale * (sampledDirection tape reported i - direction i)| +
        |(estimatedScale - exactScale) * direction i| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left herr (abs_nonneg _)) (le_refl _)

/-- In the finite supremum norm, coordinate tomography error and scale error combine
into a single error bound for the rescaled update. -/
theorem readout_update_sup_error [Fintype I] [DecidableEq I] (tape : List I)
    (x reported direction : I → ℝ) (exactScale estimatedScale ε : ℝ)
    (herr : ‖sampledDirection tape reported - direction‖ ≤ ε) :
    ‖readoutUpdate tape x reported estimatedScale -
      (fun i => x i + exactScale * direction i)‖ ≤
      |estimatedScale| * ε + |estimatedScale - exactScale| * ‖direction‖ := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans herr
  refine (pi_norm_le_iff_of_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) hε)
    (mul_nonneg (abs_nonneg _) (norm_nonneg _)))).mpr (fun i => ?_)
  have hc : |sampledDirection tape reported i - direction i| ≤ ε := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg hε).mp herr i
  have hi : |direction i| ≤ ‖direction‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm direction i
  have hb := readout_update_coordinate_error tape x reported direction exactScale estimatedScale ε i hc
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using
    hb.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hi (abs_nonneg _)))

/-- A coordinate absent from the sample tape stays exactly at its baseline value. -/
theorem readout_update_unsampled [DecidableEq I] (tape : List I) (x reported : I → ℝ)
    (scale : ℝ) (i : I) (hi : i ∉ tape.toFinset) : readoutUpdate tape x reported scale i = x i := by
  unfold readoutUpdate sampledDirection
  rw [ite_eq_right hi, mul_zero, add_zero]

/-- The coordinates whose numerical values really change in the update. -/
noncomputable def changedCoordinates [Fintype I] [DecidableEq I]
    (tape : List I) (x reported : I → ℝ) (scale : ℝ) : Finset I :=
  Finset.univ.filter (fun i => readoutUpdate tape x reported scale i ≠ x i)

/-- The actual changed coordinate count is bounded by the number of samples, even if
the tape contains duplicate labels or the update scale is zero. -/
theorem readout_changed_card_le [Fintype I] [DecidableEq I]
    (tape : List I) (x reported : I → ℝ) (scale : ℝ) :
    (changedCoordinates tape x reported scale).card ≤ tape.length := by
  refine (Finset.card_le_card ?_).trans (List.toFinset_card_le (l := tape))
  intro i hi
  have hchange := (Finset.mem_filter.mp hi).2
  by_contra hn
  exact hchange (readout_update_unsampled tape x reported scale i hn)

/-- Rows reading a specified coordinate, obtained as the inverse image of the
row-to-input dependency relation. -/
def dependentRows [Fintype R] [DecidableEq I] (inputs : R → Finset I) (i : I) : Finset R :=
  Finset.univ.filter fun r => i ∈ inputs r

/-- The row set touched by the distinct labels in a sample tape. -/
def touchedRows [Fintype R] [DecidableEq I] [DecidableEq R]
    (inputs : R → Finset I) (tape : List I) : Finset R :=
  tape.toFinset.biUnion (dependentRows inputs)

/-- A row outside the touched set sees exactly the same local input after the update. -/
theorem row_eval_unchanged_outside_touched [Fintype R] [DecidableEq I] [DecidableEq R]
    (inputs : R → Finset I) (eval : (r : R) → ({i : I // i ∈ inputs r} → ℝ) → ℝ)
    (tape : List I) (x reported : I → ℝ) (scale : ℝ) (r : R)
    (hr : r ∉ touchedRows inputs tape) :
    eval r (fun i => readoutUpdate tape x reported scale i.val) = eval r (fun i => x i.val) := by
  apply congrArg (eval r)
  funext i
  have hi : i.val ∉ tape.toFinset := by
    intro him
    apply hr
    exact Finset.mem_biUnion.mpr ⟨i.val, him, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩⟩
  exact readout_update_unsampled tape x reported scale i.val hi

/-- A reverse fan-out bound limits the total rows that must be recomputed. -/
theorem touched_rows_card_le [Fintype R] [DecidableEq I] [DecidableEq R]
    (inputs : R → Finset I) (tape : List I) (fanout : ℕ)
    (hfanout : ∀ i, (dependentRows inputs i).card ≤ fanout) :
    (touchedRows inputs tape).card ≤ tape.length * fanout := by
  have h := Finset.card_biUnion_le_card_mul tape.toFinset (dependentRows inputs) fanout
    (fun i _ => hfanout i)
  exact h.trans (Nat.mul_le_mul_right _ (List.toFinset_card_le (l := tape)))

/-- One charge for each changed coordinate and one charge for each touched row give a
sample-count budget with explicit reverse fan-out. -/
theorem readout_update_work_le [Fintype I] [Fintype R] [DecidableEq I] [DecidableEq R]
    (inputs : R → Finset I) (tape : List I) (x reported : I → ℝ) (scale : ℝ)
    (fanout coordinateCost rowCost : ℕ)
    (hfanout : ∀ i, (dependentRows inputs i).card ≤ fanout) :
    (changedCoordinates tape x reported scale).card * coordinateCost +
      (touchedRows inputs tape).card * rowCost ≤
        tape.length * (coordinateCost + fanout * rowCost) := by
  rw [Nat.mul_add, ← Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (readout_changed_card_le tape x reported scale))
    (Nat.mul_le_mul_right _ (touched_rows_card_le inputs tape fanout hfanout))

end Qatlib.Concepts.QuantumNewton
