/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Transfer.Terminal

@[expose] public section

/-!
# The two terminal neighbours of an intermediate site

The two overlaps multiply. Their square leaves a diagonal term unchanged
and multiplies the off-diagonal readout by the squared cosine.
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

variable (θ t : ℝ)

/-- The Z readout after the first mixer, including both adjacent leaves. -/
def weightedZ (a : Index) :=
  (Real.cos (2*θ) : ℂ) * z a + (Real.sin (2*θ) : ℂ) * (Real.cos t : ℂ)^2 * y a

/-- Attaching the two leaves leaves the identity invariant. -/
theorem weight_one (a : Index) : one a * (overlap t a)^2 = one a := by
  rcases classify a with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [overlap_same,one_pow,mul_one]
  · rw [opposite_one,zero_mul]

/-- The weighted readout of the parent of two terminal sites. -/
theorem weight_read (a : Index) : readZ θ a * (overlap t a)^2 = weightedZ θ t a := by
  rw [readZ,weightedZ]
  rcases classify a with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [overlap_same]
    simp [y,x]
  · rw [overlap_opposite,z,opposite_one]
    ring

/-- The first bond transforms the weighted readout into a Y term and a Z term. -/
theorem transfer_weight (a : Index) :
    transfer t (weightedZ θ t) a = (Real.cos (2*θ) : ℂ) * Real.sin t * y a -
      (Real.sin (2*θ) : ℂ) * (Real.cos t : ℂ)^2 * Real.sin t * z a := by
  have he : transfer t (weightedZ θ t) a =
      (Real.cos (2*θ) : ℂ) * transfer t z a +
      (Real.sin (2*θ) : ℂ) * (Real.cos t : ℂ)^2 * transfer t y a := by
    simp only [transfer,weightedZ,mul_add,Finset.sum_add_distrib]
    congr 1
    all_goals
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
  rw [he,transfer_z,transfer_y]
  ring

variable (r : ℝ)

/-- Exact branch response as a function of the two external indices. -/
def middleWeight (a b : Index) :=
  overlap r b * overlap t a +
    Real.sin r * y b * ((Real.cos (2*θ) : ℂ) * Real.sin t * y a -
      (Real.sin (2*θ) : ℂ) * (Real.cos t : ℂ)^2 * Real.sin t * z a)

/-- The parent trace followed by the first cost transfer computes the
closed formula for a branch. -/
theorem reduce_middle (a b : Index) :
    transfer t (fun c => (overlap r b * one c + Real.sin r * y b * readZ θ c) *
      (overlap t c)^2) a = middleWeight θ t r a b := by
  rw [middleWeight,← transfer_weight θ t a,← transfer_one t a]
  simp only [transfer,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [add_mul,mul_assoc (overlap r b),weight_one,mul_assoc _ (readZ θ c),weight_read]
  ring

end Transfer

end TwoLayer

end Qatlib.Papers.QAOAOrig14.MainResults
