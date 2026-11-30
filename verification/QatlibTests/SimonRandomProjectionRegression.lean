/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SimonSymKey16.RandomAnalysis.RandomProjection

/-!
# Uniform permutation projection consumer

On two binary coordinates the rates for equal and different shifts are
respectively one third and two thirds.
-/

set_option warningAsError true

open Qatlib.Papers.SimonSymKey16.RandomAnalysis

example : uniformFraction (Equiv.Perm (ZMod 2 × ZMod 2))
    (fun σ => (σ (0, 0)).1 + 0 = (σ (0, 1)).1 + 0) = 1 / 3 := by
  rw [shifted_projection_collision_fraction (by simp) _ _ (by decide) 0 0]
  norm_num

example : uniformFraction (Equiv.Perm (ZMod 2 × ZMod 2))
    (fun σ => (σ (0, 0)).1 + 0 = (σ (0, 1)).1 + 1) = 2 / 3 := by
  rw [shifted_projection_collision_fraction (by simp) _ _ (by decide) 0 1]
  norm_num

#print axioms random_feistel_reference_collision
