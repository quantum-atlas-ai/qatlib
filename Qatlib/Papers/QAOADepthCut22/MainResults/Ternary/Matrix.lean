/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Exact

@[expose] public section

/-!
# An unconditional bridge to the original matrix

The reflected positive triangle supplies all the directed couplings.
To certify a new column it suffices to enclose earlier columns. The
numerical scan never needs entries with a later column index.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

open Definitions Message

namespace Input

variable {p : ℕ} (β γ : Fin p → ℝ)

/-- The exact mathematical input represented by a finite pair of angle lists.
Out-of-range entries can be set to zero. -/
def physical : Input where
  beta i := if h : i < p then β ⟨i,h⟩ else 0
  gamma i := if h : i < p then γ ⟨i,h⟩ else 0
  matrix i j := if h : i < p ∧ j < p then
      G β γ p (left ⟨i,h.1⟩) (left ⟨j,h.2⟩) else 0

theorem physical_agrees : (physical β γ).agreesWith β γ (upper (G β γ p)) := by
  refine ⟨fun i => ?_,fun i => ?_,fun i j _ => ?_⟩
  · simp [physical]
  · simp [physical]
  · simp [physical,upper]

/-- Every matrix element needed in the triangular scan is the result
of the scan on a shorter prefix. -/
theorem physical_column (i j : ℕ) (hi : i < j) (hj : j < p) :
    (physical β γ).matrix i j = (physical β γ).read j i := by
  let r : Fin p := ⟨i,hi.trans hj⟩
  let s : Fin p := ⟨j,hj⟩
  have hrs : r < s := hi
  exact ((physical_agrees β γ).2.2 r s hrs).trans
    ((physical β γ).read_column (physical_agrees β γ) hrs).symm

/-- The last scan computes the center row of the paper. -/
theorem physical_center (r : Fin p) :
    (physical β γ).read p r = G β γ p (middle p) (left r) :=
  (physical β γ).read_center (physical_agrees β γ) r

end Input

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
