/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Transfer.Mixing

@[expose] public section

/-!
# Tracing out the measured bit

An unobserved site forces the two second-layer indices to coincide.
For a measured site keep the rotated sign observable.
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

variable (β : Fin 2 → ℝ) (F : Index → Index → ℂ)

/-- Summing over the final bit at an unmeasured site removes its final
mixer even in the presence of an arbitrary two-time factor. -/
theorem forget :
    ∑ a : Bits 2, f β a * F (before a) (after a) =
      (1/2 : ℂ) * ∑ a, ∑ j : Bool, mix (β 0) a (same j) * F a (same j) := by
  rw [history_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← trace_sum (fun b => mix (β 0) a b * F a b),Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  change (∑ j, f β (history a b j) * F a b) = _
  simp only [history_weight,← Finset.sum_mul,← Finset.mul_sum,mix_identity]
  ring

/-- Effective final readout on a pair of bits before the second mixer. -/
def readZ (θ : ℝ) (b : Index) :=
  (Real.cos (2*θ) : ℂ) * z b + (Real.sin (2*θ) : ℂ) * y b

/-- Summing over the measured bit gives the exact rotated observable
without assuming the preceding cost phases are independent. -/
theorem observe :
    ∑ a : Bits 2, f β a * spin (a (middle 2)) * F (before a) (after a) =
      (1/2 : ℂ) * ∑ a, ∑ b, mix (β 0) a b * readZ (β 1) b * F a b := by
  rw [history_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  change (∑ j, f β (history a b j) * spin j * F a b) = _
  rw [← Finset.sum_mul]
  simp only [history_weight,mul_assoc,← Finset.mul_sum,mix_sign,readZ]

end Transfer

end TwoLayer

end Qatlib.Papers.QAOAOrig14.MainResults
