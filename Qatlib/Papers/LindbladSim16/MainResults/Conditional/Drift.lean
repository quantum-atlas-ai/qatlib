/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Draw.Quarter

@[expose] public section

/-!
# Independent extra positions for drift coefficients
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Conditional

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (Small vacant support support_card count_support)

variable {X Y : Type} {k r h m q D : ℕ}
variable [DecidableEq X] {z : X} {p : Fin k → Fin r × X}

open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Refinement (Groups)
open Qatlib.Papers.LindbladSim16.MainResults.Mass
  (freeMass normalization activeMass jump background)
open Qatlib.Papers.LindbladSim16.MainResults.Truncation
  (compressed compressed_pos identity_branch bypass)
open scoped Classical

variable (L : Lists D m q) {t : ℝ}

set_option synthInstance.maxSize 4096

open Qatlib.Papers.LindbladSim16.MainResults.Draw
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (labels)
open Qatlib.Concepts.BlockEncoding.EncodingCore

/-- Non-bypass coefficient masses in the drift row. -/
def driftTable (t : ℝ) (a : Label m q) :=
  if a = zeroLabel m q then (0:ℝ) else ‖(L.rows t).coeff none a‖

theorem drift_nonneg (t : ℝ) (a : Label m q) : 0 ≤ driftTable L t a := by
  unfold driftTable
  split
  · exact le_rfl
  · exact norm_nonneg _

theorem drift_total (ht : 0 ≤ t) :
    ∑ a, driftTable L t a = background L t := by
  have he (a : Label m q) : driftTable L t a =
      ‖(L.rows t).coeff none a‖ - (if a = zeroLabel m q then 1 else 0) := by
    by_cases ha : a = zeroLabel m q
    · subst a
      have hi : (L.rows t).coeff none (zeroLabel m q) = 1 := rfl
      simp [driftTable,hi]
    · simp [driftTable,ha]
  simp only [he,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact Mass.blank_drift L ht

/-- This prior is independent of the purifier record. -/
def driftPrior (t : ℝ) (r : ℕ) :=
  prior (r * ∑ a, driftTable L t a) (fun _ => 1)

/-- The live coin probability depends only on the jump count k. -/
def driftTrial (t : ℝ) (r h k : ℕ) : Trial (Label m q) r h → ℝ :=
  trial (slot r (zeroLabel m q) (driftTable L t)) (driftPrior L t r)
    (freeMass (background L t) (r-k) (h-k))

theorem drift_ok (ht : 0 ≤ t) (hs : r*(t*L.scale) ≤ Real.log 2) (h k : ℕ) :
    Budget h (driftPrior L t r) (freeMass (background L t) (r-k) (h-k)) := by
  have hh := short_rates L ht hs
  rw [driftPrior,drift_total L ht]
  exact drift_budget hh.1.1 hh.2.1 _ _

/-- Before enforcing disjointness and the total count test, summing over
all orders yields this common factor for the extra coefficients. -/
theorem drift_group (ht : 0 ≤ t) (hr : 0 < r) (hs : r*(t*L.scale) ≤ Real.log 2)
    (k : ℕ) (a : Small (zeroLabel m q) r h) :
    (∑ s : Trial (Label m q) r h,
      if pass (zeroLabel m q) s ∧ output (zeroLabel m q) s.2 = a then
        4 * driftTrial L t r h k s else 0) =
      (∏ i ∈ support a, ‖(L.rows t).coeff none (a.val i)‖) /
        freeMass (background L t) (r-k) (h-k) := by
  have he := amplified hr (drift_nonneg L t) (drift_ok L ht hs h k) a
  rw [one_mul] at he
  refine he.trans (congrArg (· / _) (Finset.prod_congr rfl fun i hi => ?_))
  exact ite_eq_right (Finset.mem_filter.mp hi).2

end Qatlib.Papers.LindbladSim16.MainResults.Conditional
