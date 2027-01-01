/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Mass.Weight

@[expose] public section

/-!
# Normalization of the compressed simulator from its input specification
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Mass

open Polynomial
open Matrix
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Truncation
open Qatlib.Concepts.BlockEncoding.EncodingCore

variable {A I J : Type} {D r h k l m q : ℕ}

variable (L : Lists D m q) {t : ℝ}

/-- Drift weight contributed by nonidentity terms in the blank row. -/
def background (t : ℝ) := t*(L.h + L.v/2)

/-- Each jump position contributes its original coefficient mass times
the square root of the elementary time. A blank position contributes one. -/
def jump (t : ℝ) : Option (Fin m) → ℝ
  | none => 1
  | some j => Real.sqrt t * L.c j

theorem blank_drift (ht : 0 ≤ t) :
    drift (L.rows t) (bypass m q) = background L t := by
  change (L.rows t).mass none - 1 = _
  rw [L.drift_mass ht,background]
  ring

theorem jump_forced (t : ℝ) : forced (L.rows t) (bypass m q) = jump L t := by
  funext j
  cases j with
  | none => rfl
  | some j => exact L.jump_mass t j

theorem jump_activity (ht : 0 ≤ t) :
    activity (L.rows t) (bypass m q) = t*L.v := by
  rw [activity,Fintype.sum_option]
  simp only [jump_forced,jump,one_pow,mul_pow,Real.sq_sqrt ht,←Finset.mul_sum,Lists.v]
  ring

/-- The row mass in closed form for every retained purifier label. -/
def rowMass (t : ℝ) (j : Small (none : Option (Fin m)) r h) :=
  (∏ i, jump L t (j.val i)) *
    freeMass (background L t) (r-count none j.val) (h-count none j.val)

theorem row_mass (ht : 0 ≤ t) (j : Small (none : Option (Fin m)) r h) :
    (compressed (L.rows t) (bypass m q) r h).mass j = rowMass L t j := by
  have hm := mass (L.rows t) (bypass m q) (identity_branch L t) j
  rw [blank_drift L ht,jump_forced] at hm
  exact hm

/-- The compressed normalization uses only the row masses of the
original input and the two integer budgets. -/
theorem row_weight (ht : 0 ≤ t) (r h : ℕ) :
    (compressed (L.rows t) (bypass m q) r h).weight =
      normalization (background L t) (t*L.v) r h := by
  rw [weight _ _ (identity_branch L t),blank_drift L ht,jump_activity L ht]

end Qatlib.Papers.LindbladSim16.MainResults.Mass
