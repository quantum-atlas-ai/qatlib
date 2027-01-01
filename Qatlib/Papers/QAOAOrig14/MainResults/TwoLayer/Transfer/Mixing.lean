/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Transfer.Pair

@[expose] public section

/-!
# Exact contraction of a mixer pair

Trace the common final bit, either with no observable or with the sign
readout. Diagonal and off-diagonal entries give the Pauli Z and Y terms.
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

open Complex (I)

variable (β : ℝ)

/-- Diagonal contraction of the two mixer factors gives the identity. -/
theorem mix_identity (a : Index) :
    ∑ j : Bool, mix β a (same j) = one a := by
  have h : (Real.sin β : ℂ)^2 + (Real.cos β : ℂ)^2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq β
  rw [Complex.ofReal_sin,Complex.ofReal_cos] at h
  rcases a with ⟨_|_,_|_⟩ <;>
    simp only [Fintype.sum_bool,mix,q,one,Real.cos_neg,Real.sin_neg,
      Complex.ofReal_neg] <;> norm_num <;> ring_nf <;> rw [Complex.I_sq] <;>
    linear_combination h

/-- Trace a measured sign through one mixer, keeping both input indices. -/
theorem mix_sign (a : Index) :
    ∑ j : Bool, mix β a (same j) * spin j =
      (Real.cos (2*β) : ℂ) * z a + (Real.sin (2*β) : ℂ) * y a := by
  rcases a with ⟨_|_,_|_⟩ <;>
    simp [mix,q,z,y,x,one,Message.spin,Real.cos_two_mul',
      Real.sin_two_mul] <;> ring_nf <;> rw [Complex.I_sq] <;> ring

/-- Matrix diagonal selection, used after tracing a site. -/
theorem trace_sum (F : Index → ℂ) :
    ∑ b, one b * F b = ∑ j : Bool, F (same j) := by
  rw [sum_index]
  simp [one,same,opposite]

/-- A mixed identity remains the identity. -/
theorem mix_one (a : Index) :
    ∑ b, mix β a b * one b = one a := by
  simp_rw [mul_comm (mix β a _)]
  rw [trace_sum,mix_identity]

/-- The paired basis identity is the sum of diagonal entries. -/
theorem same_one (j : Bool) : one (same j) = 1 := by simp [one]

/-- Off-diagonal entries vanish under the trace. -/
theorem opposite_one (j : Bool) : one (opposite j) = 0 := by
  cases j <;> simp [one]

end Transfer

end TwoLayer

end Qatlib.Papers.QAOAOrig14.MainResults
