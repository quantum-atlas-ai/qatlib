/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Measurement.ClusterPatterns.WireComposition.PauliMixtureTwirling

@[expose] public section

/-!
# The bit-flip mixture

The parameter is the probability of flipping. Trace preservation is algebraic for
every real parameter. Positivity of both weights is required to build a channel.
-/

open scoped Matrix
open Qatlib.Concepts.ClusterPatterns.WireComposition
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Concepts.ChannelProducts.BitFlip
noncomputable section

/-- Mix the identity and Pauli X conjugations with flip probability p. -/
def flip (p : ℝ) (ρ : Operator 2) : Operator 2 :=
  ((1 - p : ℝ) : ℂ) • ρ + (p : ℂ) • (pauliXChoice true * ρ * (pauliXChoice true)ᴴ)

/-- The X branch exchanges the two basis labels on both axes. -/
theorem flip_apply (p : ℝ) (ρ : Operator 2) (i j : Fin 2) :
    flip p ρ i j = (1 - (p : ℂ)) * ρ i j + (p : ℂ) * ρ (1 - i) (1 - j) := by
  simp only [flip, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_sub, Complex.ofReal_one]
  rw [pauliXChoice_true, conj_pauliX_true]

/-- Both conjugations preserve trace and their real weights sum to one. -/
theorem flip_trace (p : ℝ) (ρ : Operator 2) : Matrix.trace (flip p ρ) = Matrix.trace ρ := by
  have h := trace_conjBranch_unitary _ (pauliXChoice_unitary true) ρ
  rw [conjBranch_apply] at h
  rw [flip, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, h]
  simp only [Complex.ofReal_sub, Complex.ofReal_one, smul_eq_mul]
  ring

open scoped ComplexOrder

/-- Nonnegative weights produce a completely positive trace-preserving map. -/
def channel (p : ℝ) (hp : p ∈ Set.Icc 0 1) : QuantumChannel 2 2 where
  map := ((1 - p : ℝ) : ℂ) • (QuantumChannel.id 2).map + (p : ℂ) • conjBranch (pauliXChoice true)
  completelyPositive := by
    apply CompletelyPositive.add
    · intro r A hA
      change (((1 - p : ℝ) : ℂ) • A).PosSemidef
      exact Matrix.PosSemidef.smul hA (RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr hp.2))
    · intro r A hA
      change ((p : ℂ) • ChannelAmplification (conjBranch (pauliXChoice true)) r A).PosSemidef
      exact Matrix.PosSemidef.smul (completelyPositive_conjBranch (pauliXChoice true) r A hA)
        (RCLike.ofReal_nonneg.mpr hp.1)
  tracePreserving := flip_trace p

/-- The channel realizes the entrywise mixture on arbitrary matrices. -/
theorem channel_apply (p : ℝ) (hp : p ∈ Set.Icc 0 1) (ρ : Operator 2) :
    (channel p hp).map ρ = flip p ρ := rfl

/-- No flips leave the input unchanged. -/
theorem flip_zero (ρ : Operator 2) : flip 0 ρ = ρ := by
  simp [flip]

/-- Certain flips act by X conjugation. -/
theorem flip_one (ρ : Operator 2) :
    flip 1 ρ = pauliXChoice true * ρ * (pauliXChoice true)ᴴ := by
  simp [flip]

/-- Use the probability of leaving the input untouched as the parameter. -/
def keep (q : ℝ) (ρ : Operator 2) : Operator 2 := flip (1 - q) ρ

/-- Complementing a flip probability supplies the equivalent no-flip parameter. -/
theorem keep_complement (p : ℝ) (ρ : Operator 2) : keep (1 - p) ρ = flip p ρ := by
  rw [keep, sub_sub_cancel]

end
end Qatlib.Concepts.ChannelProducts.BitFlip
