/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Mass.Sparse
public import Qatlib.Papers.LindbladSim16.MainResults.Completion.Probability
public import Qatlib.Papers.LindbladSim16.MainResults.Addressed.Records

@[expose] public section

/-!
# Two preparation laws evaluated on sparse words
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

open Qatlib.Papers.LindbladSim16.MainResults.Addressed (LabelPair)
open Qatlib.Papers.LindbladSim16.MainResults.Completion (indicatorProb purifierProb)

variable (L : Lists D m q) {t : ℝ}

set_option synthInstance.maxSize 4096

/-- Empty rows select the vacant word. In a nonempty row, only words
whose first components match that row have positive mass. -/
def indicator (t : ℝ) (j : Small (bypass m q).1 r h) (x : LabelPair (bypass m q) r h) :=
  if x.1 = j then
    if 0 < activeMass L t j then
      (if labels x.2.val = j.val then jointMass L t x.2 else 0)/activeMass L t j
    else if x.2 = vacant (bypass m q) r h then (1:ℝ) else 0
  else 0

/-- The purifier uses the same active row weights, squared. -/
def purifier (t : ℝ) (x : LabelPair (bypass m q) r h) :=
  if x.2 = vacant (bypass m q) r h then
    activeMass L t x.1 ^ 2/normalization (background L t) (t*L.v) r h
  else 0

theorem indicator_eq (ht : 0 ≤ t) (j : Small (bypass m q).1 r h)
    (x : LabelPair (bypass m q) r h) :
    indicatorProb (compressed (L.rows t) (bypass m q) r h) (vacant (bypass m q) r h) j x =
      indicator L t j x := by
  rw [indicatorProb,indicator,active_mass L ht j,joint_mass L t j x.2]

theorem purifier_eq (ht : 0 ≤ t) (x : LabelPair (bypass m q) r h) :
    purifierProb (compressed (L.rows t) (bypass m q) r h) (vacant (bypass m q) r h) x =
      purifier L t x := by
  rw [purifierProb,purifier,active_mass L ht x.1,row_weight L ht]

end Qatlib.Papers.LindbladSim16.MainResults.Mass
