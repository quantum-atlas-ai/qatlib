/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.DirectProgram

@[expose] public section

/-!
# Clean accuracy of the unamplified word

The degree can be chosen separately at each pulse. A certificate specifies
the actual sequence of rotations and walk steps.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Direct

open Matrix
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Papers.RepeatedLind23.MainResults.Signal

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
open Polynomial
open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.EncodingCore

/-- Sufficient conditions for accuracy on the entire initialized subspace. -/
def Sufficient (t η : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ 2 * |t| ≤ (n : ℝ)+1 ∧ exponentialTaylorError t n ≤ η^2/4

/-- Unitarity and clean accuracy of the word for every factorization of
the indicated phase. No successful measurement or amplification is required. -/
theorem word_accuracy {A : Matrix I I ℂ} {U : Matrix H H ℂ} {F : Matrix H I ℂ}
    (ha : A.IsHermitian) (h : ProjectedUnitaryEncoding A U F F)
    {t η : ℝ} {n : ℕ} (he : 0 < η) (hd : Sufficient t η n)
    {q : ℂ[X]} (s : Sequence (2*n) (phase t n) q) :
    evaluate (oracle U) (word F n s) ∈ Matrix.unitaryGroup _ ℂ ∧
      ‖evaluate (oracle U) (word F n s) * frame F - frame F * HamiltonianEvolution A t‖ ≤ η := by
  have hc : ‖A‖ ≤ 1 := by
    rw [← h.encoded]
    exact l2_norm_compress_le_one h.left_isometry h.unitary h.right_isometry
  have hf : IsIsometry (frame F) := by
    apply scaleEightFrame_isometry
    exact averageFrame_isIsometry (averageFrame_isIsometry h.left_isometry)
  have hu : evaluate (oracle U) (word F n s) ∈ Matrix.unitaryGroup _ ℂ :=
    (word_legal h.left_isometry s).evaluate_unitary (tensorGate_unitary (one_mem _)
      (controlOracle_unitary (parallelOracle_unitary (J := Bool) h.unitary)))
  refine ⟨hu,?_⟩
  have hb := clean_bound hf hu (hamiltonianEvolution_unitary ha t)
  rw [word_block ha h t s] at hb
  have he' := approximation_error ha hc t hd.1 hd.2.1
  nlinarith [hd.2.2]

/-- A sufficient degree always admits a sequence of exactly twice the degree
in walk shifts before the compensating power. -/
theorem sequence_exists {t η : ℝ} {n : ℕ} (hd : Sufficient t η n) :
    ∃ q, Nonempty (Sequence (2*n) (phase t n) q) := by
  obtain ⟨q,hq⟩ := complete (phase_degree t n) (phase_bound t n hd.2.1)
  exact ⟨q,factor_pair hq⟩

end Qatlib.Papers.RepeatedLind23.MainResults.Direct
