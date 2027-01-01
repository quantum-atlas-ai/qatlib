/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Draw.Residual
public import Qatlib.Papers.LindbladSim16.MainResults.Draw.Accepted
public import Qatlib.Papers.LindbladSim16.MainResults.Mass.Sparse

@[expose] public section

/-!
# A physical sampling law for the compressed purifier
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Draw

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

/-- Jump labels weighted by squared coefficient masses. Blank is
excluded from every active slot, including when the rate vanishes. -/
def jumpTable (t : ℝ) (j : Option (Fin m)) :=
  if j = none then 0 else jump L t j ^ 2

theorem jump_nonneg (t : ℝ) (j : Option (Fin m)) : 0 ≤ jumpTable L t j := by
  unfold jumpTable
  split
  · exact le_rfl
  · exact sq_nonneg _

theorem jump_total (ht : 0 ≤ t) : ∑ j, jumpTable L t j = t*L.v := by
  simp [Fintype.sum_option,jumpTable,jump,mul_pow,Real.sq_sqrt ht,←Finset.mul_sum,Lists.v]

/-- The count register before rejection. -/
def jumpPrior (t : ℝ) (r h : ℕ) :=
  prior (r * ∑ a, jumpTable L t a) (residual (background L t) r h)

/-- Independent proposal, with all inactive marks still recorded. -/
def jumpTrial (t : ℝ) (r h : ℕ) : Trial (Option (Fin m)) r h → ℝ :=
  trial (slot r none (jumpTable L t)) (jumpPrior L t r h)
    (normalization (background L t) (t*L.v) r h)

theorem jump_ok (ht : 0 ≤ t) (hs : r*(t*L.scale) ≤ Real.log 2) (h : ℕ) :
    Budget h (jumpPrior L t r h) (normalization (background L t) (t*L.v) r h) := by
  have hh := short_rates L ht hs
  rw [jumpPrior,jump_total L ht]
  exact jump_budget hh.1.1 (mul_nonneg ht L.v_nonneg) hh.2.2 _

theorem jump_product (t : ℝ) (j : Small (none : Option (Fin m)) r h) :
    residual (background L t) r h (support j).card *
      (∏ i ∈ support j, jumpTable L t (j.val i)) = activeMass L t j ^ 2 := by
  rw [activeMass,mul_pow,←Finset.prod_pow, mul_comm]
  refine congrArg (· * _) (Finset.prod_congr rfl fun i hi => ?_)
  exact ite_eq_right (Finset.mem_filter.mp hi).2

/-- All orders and all padding together produce the desired probability
of each retained purifier word. -/
theorem jump_groups (ht : 0 ≤ t) (hr : 0 < r) (hs : r*(t*L.scale) ≤ Real.log 2) (h : ℕ) :
    Groups (accepted (jumpTrial L t r h) (pass none))
      (fun j => activeMass L t j ^ 2 / normalization (background L t) (t*L.v) r h)
      (fun s => output none s.2) := by
  apply accepted_groups
  intro j
  have he := amplified hr (jump_nonneg L t) (jump_ok L ht hs h) j
  rw [jump_product L] at he
  exact he

end Qatlib.Papers.LindbladSim16.MainResults.Draw
