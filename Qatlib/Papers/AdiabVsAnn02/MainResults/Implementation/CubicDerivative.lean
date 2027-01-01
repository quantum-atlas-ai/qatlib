/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicStencil
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# First mesh derivatives of the three exact coefficients

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Filter Coherent Tunneling Triple ActionRate
open Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking (position factor scale)
open scoped Topology ContDiff
variable {n m k i j q : ℕ} {s t a b c d x y z θ φ u v E C h ε δ κ : ℝ} {f g : ℕ → ℝ}

namespace TunnelingRate

/-- Drive amplitude and its signed derivative. -/
theorem field_derivative (t κ : ℝ) : HasDerivAt (fieldAt t κ) (fieldShift t κ) 0 := by
  have hi := hasDerivAt_id' (0:ℝ)
  have he := ((((hi.mul_const κ).const_add t).const_sub 1).const_mul 2).mul
    ((hi.const_sub 1).mul ((hi.const_mul 2).const_sub 1))
  convert he using 1
  · rfl
  unfold fieldShift
  norm_num
  ring

/-- The first diagonal displacement includes the binomial driver correction. -/
theorem mid_derivative (q : ℕ) (t κ x : ℝ) :
    HasDerivAt (middle q t κ x) (midShift q t κ x) 0 := by
  have hi := hasDerivAt_id' (0:ℝ)
  have he := (field_derivative t κ).add (((hi.mul_const κ).const_add t).mul
    (((hi.mul_const (costShift q x)).const_add (gSym q x)).add
      ((hi.pow 2).mul_const (8/3*x))))
  convert he using 1
  · rfl
  unfold midShift
  norm_num
  ring

/-- The two edge shifts differ because the grid is j/n. -/
theorem fwd_derivative (t κ : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (forward t κ x) (fwdShift t κ x) 0 := by
  have hi := ((hasDerivAt_id' (0:ℝ)).const_add x).mul_const (1-x)
  have he := (field_derivative t κ).mul (hi.sqrt (by
    simpa using (mul_pos hx.1 (sub_pos.mpr hx.2)).ne'))
  convert he using 1
  · rfl
  unfold fwdShift fieldAt
  simp only [add_zero]
  ring

/-- Left hopping uses the complementary factor under the square root. -/
theorem bwd_derivative (t κ : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (backward t κ x) (bwdShift t κ x) 0 := by
  have hi := ((hasDerivAt_id' (0:ℝ)).const_add (1-x)).const_mul x
  have he := (field_derivative t κ).mul (hi.sqrt (by
    simpa using (mul_pos hx.1 (sub_pos.mpr hx.2)).ne'))
  convert he using 1
  · rfl
  unfold bwdShift fieldAt
  simp only [add_zero]
  ring

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
