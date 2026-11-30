/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.BoundedLearn24.Separation
import Mathlib.Tactic.NormNum

open Qatlib.Concepts.PoolSignatures.Decoding
open Qatlib.Papers.BoundedLearn24.Separation

private def sample (i : Bool) : Finset Bool := {i}

private def hits (i : Bool) : Finset Bool := {!i}

private def neighbors (a : Bool) : Finset Bool := {!a}

private theorem exactHits : ExactHits neighbors sample hits := by
  intro i a
  cases i <;> cases a <;> simp [neighbors, sample, hits]

private theorem separates : Separates neighbors sample := by
  intro a b h
  refine ⟨b, by simp [sample], ?_⟩
  intro v hv
  have he : v = b := by simpa [sample] using hv
  simpa only [he] using h

example : recover sample hits true = {false} := recover_eq neighbors sample hits exactHits separates true

example : 2 / (9 * (2 : ℝ)) ≤ separatesProbability (1 / (3 * (2 : ℝ))) 2 :=
  separation_probability_lower 2 2 (by decide) le_rfl
