/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Transfer.Trace
public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Transfer.Contraction
public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Transfer.Moments

@[expose] public section

/-!
# Exact elimination of terminal and intermediate histories

The final trace at the intermediate site makes the second-layer
interaction of each terminal site cancel. Keep its first-layer
overlap until the branch itself is summed.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

namespace TwoLayer

open Filter Topology
open Qatlib.Papers.QAOADepthCut22.MainResults

namespace Transfer

open Definitions
open Message (spin middle left right)
open scoped ComplexConjugate

variable (β γ : Fin 2 → ℝ)

/-- Branch weight before removal of the second layer. -/
def endSum (a b : Index) :=
  (1/2 : ℂ) * ∑ c, ∑ j : Bool, mix (β 0) c (same j) *
    (factor (γ 0) a c * factor (γ 1) b (same j))

/-- The entire terminal contribution depends on its parent's two pairs
and is independent of the parent's measured bit. -/
theorem leaf_sum (a : Bits 2) :
    terminal (f β) (link γ) a = endSum β γ (before a) (after a) := by
  simp only [terminal,link_factors]
  exact forget β (fun c d => factor (γ 0) (before a) c * factor (γ 1) (after a) d)

/-- No second cost factor survives when the parent's second pair is diagonal. -/
theorem end_same (a : Index) (j : Bool) :
    endSum β γ a (same j) = overlap (γ 0) a := by
  rw [endSum,← transfer_one,transfer]
  refine congrArg ((1/2 : ℂ) * ·) (Finset.sum_congr rfl ?_)
  intro c _
  have hd (t : Bool) : factor (γ 1) (same j) (same t) = 1 := phase_same _ _ _
  simp only [hd,mul_one,← Finset.sum_mul,mix_identity]
  rw [mul_comm]

/-- Intermediate mixer summed against the last bond. -/
theorem attached (θ t : ℝ) (a b : Index) :
    (∑ j : Bool, mix θ a (same j) * factor t b (same j)) =
      overlap t b * one a + Real.sin t * y b * readZ θ a := by
  rw [← mix_identity θ a,readZ,← mix_sign]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [phase_diagonal]
  ring

end Transfer

end TwoLayer

end Qatlib.Papers.QAOAOrig14.MainResults
