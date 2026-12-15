/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Instruments.AdaptiveCP.BranchTrace.QuantumChannel
public import Qatlib.Concepts.Information.Entropy.FiniteLocc.LOCCProgram.Entanglement
public import Qatlib.Papers.SpacetimeLB26.BellWitness
import Mathlib.Analysis.Matrix.Order

/-!
# Complete erasure and local recovery

Condition on the complete-erasure record from Lemma 10. The operation on
the live quantum register traces out its input and replaces it with a
fixed density matrix. Its identity amplification therefore factors into
the reference marginal and a replacement state. Every recovery channel
on the replacement system preserves that product form.

## References

* [BhartiHaugTanggara2026]
-/

@[expose] public section

open scoped ComplexOrder Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.FiniteLocc.LOCCProgram

namespace Qatlib.Papers.SpacetimeLB26

variable {D E F r : ℕ}

/-- Discard an input operator and prepare `σ` with its original trace. -/
noncomputable def replacementMap (σ : Operator E) : Operator D →ₗ[ℂ] Operator E where
  toFun A := A.trace • σ
  map_add' A B := by simp only [Matrix.trace_add, add_smul]
  map_smul' c A := by simp only [RingHom.id_apply, Matrix.trace_smul, smul_smul, smul_eq_mul]

/-- On an arbitrary reference extension, complete erasure discards the
live register and leaves exactly the tensor of the reference marginal
and the independently prepared replacement. -/
theorem replacementMap_amplification (σ : Operator E)
    (ρ : Matrix (Fin r × Fin D) (Fin r × Fin D) ℂ) :
    ChannelAmplification (replacementMap σ) r ρ = PartialTrace ρ ⊗ₖ σ := by
  ext i j
  rfl

/-- The trace-and-replace operation with a density matrix is a quantum channel. -/
noncomputable def replacementChannel {σ : Operator E} (hσ : IsDensityOperator σ) :
    QuantumChannel D E where
  map := replacementMap σ
  completelyPositive r A hA := by
    rw [replacementMap_amplification]
    exact (partialTrace_posSemidef hA).kronecker hσ.1
  tracePreserving A := by
    change Matrix.trace (A.trace • σ) = A.trace
    rw [Matrix.trace_smul, smul_eq_mul, hσ.2, mul_one]

/-- Composing the erased branch with any recovery channel keeps the
reference marginal fixed and changes only the replacement factor. -/
theorem replacement_recovery_amplification {σ : Operator E} (hσ : IsDensityOperator σ)
    (R : QuantumChannel E F) (ρ : Matrix (Fin r × Fin D) (Fin r × Fin D) ℂ) :
    ChannelAmplification (R.comp (replacementChannel hσ)).map r ρ =
      PartialTrace ρ ⊗ₖ R.map σ := by
  ext i j
  change R.map ((PartialTrace ρ i.1 j.1) • σ) i.2 j.2 =
    (PartialTrace ρ i.1 j.1) * R.map σ i.2 j.2
  rw [map_smul]
  rfl

/-- A conditioned density matrix on a complete-erasure branch is separable
from the reference after any recovery on the live register. -/
theorem completeErasure_separable {σ : Operator E} (hσ : IsDensityOperator σ)
    (R : QuantumChannel E F) (ρ : Matrix (Fin r × Fin D) (Fin r × Fin D) ℂ)
    (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) :
    IsSeparableState (ChannelAmplification (R.comp (replacementChannel hσ)).map r ρ) := by
  rw [replacement_recovery_amplification]
  apply (isSeparableState_iff_isSeparableMixed _).mpr
  refine ⟨1, fun _ => 1, fun _ => PartialTrace ρ, fun _ => R.map σ, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact zero_le_one
  · simp
  · intro i
    exact isDensityOperator_partialTrace hρ htrace
  · intro i
    exact R.preservesDensity hσ
  · simp [TensorGate]

/-- The final Bell overlap on the complete-erasure branch is at most one half. -/
theorem completeErasure_bell_le_half {σ : Operator E} (hσ : IsDensityOperator σ)
    (R : QuantumChannel E 2) (ρ : Matrix (Fin 2 × Fin D) (Fin 2 × Fin D) ℂ)
    (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) :
    (outerProduct (bell (false, false)) *
      ChannelAmplification (R.comp (replacementChannel hσ)).map 2 ρ).trace.re ≤ 1 / 2 :=
  (Qatlib.Papers.SpacetimeLB26.BellWitness.bell_state_witness _
    (completeErasure_separable hσ R ρ hρ htrace)).1

end Qatlib.Papers.SpacetimeLB26
