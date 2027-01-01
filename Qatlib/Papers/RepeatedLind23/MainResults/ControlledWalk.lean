/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.LiftedWalk

@[expose] public section

/-!
# The corrected controlled walk costs two block queries

A control on the conjugated flag flip is implemented by controlling only
the flip. The conjugating operations cancel on the inactive branch.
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
open Qatlib.Foundations.PureStateMath.Reflection

/-- Conjugating by the same unitary on both branches controls a conjugated gate. -/
theorem control_conjugate {V : Matrix H H ℂ} (hv : V ∈ Matrix.unitaryGroup _ ℂ)
    (B : Matrix H H ℂ) :
    (parallelOracle (J := Bool) V)ᴴ * controlOracle B * parallelOracle V =
      controlOracle (Vᴴ * B * V) := by
  have h : Vᴴ * V = 1 := by
    simpa only [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose] using hv
  rw [parallelOracle_adjoint,parallelOracle,parallelOracle,controlOracle,controlOracle,
    parallel_select_mul,parallel_select_mul]
  congr 1
  funext b
  cases b <;> simp [h]

/-- A single controlled shift. Every gate other than the two block queries
depends only on the supplied frame. -/
def shift (F : Matrix H I ℂ) : List (AdjointStep (Host H)) :=
  [.gate (controlOracle (ReflectionAbout (rangeProjector (hamiltonianFrame F)))),
    .backward, .gate (controlOracle (swapBit (Bool × H))), .forward]

omit [DecidableEq I] in
/-- Exact count of queries in both directions and of fixed gates. -/
theorem shift_count (F : Matrix H I ℂ) :
    adjointQueryCount (shift F) = 2 ∧ adjointGateCount (shift F) = 2 := ⟨rfl,rfl⟩

/-- The fixed gates of a controlled shift are unitary. -/
theorem shift_legal {F : Matrix H I ℂ} (hf : IsIsometry F) :
    WellFormedAdjointCircuit (shift F) := by
  have hi : IsIsometry (hamiltonianFrame F) :=
    averageFrame_isIsometry (averageFrame_isIsometry hf)
  have hu := reflectionAbout_unitary (rangeProjector_isOrthogonalProjector hi)
  simp only [shift,WellFormedAdjointCircuit.gate_cons_iff,
    WellFormedAdjointCircuit.forward_cons_iff,WellFormedAdjointCircuit.backward_cons_iff]
  exact ⟨controlOracle_unitary hu,controlOracle_unitary swap_unitary,by simp⟩

omit [DecidableEq I] in
/-- Evaluating the word at the original oracle implements the controlled lifted walk. -/
theorem shift_eval {U : Matrix H H ℂ} (hu : U ∈ Matrix.unitaryGroup _ ℂ)
    (F : Matrix H I ℂ) :
    evaluate (oracle U) (shift F) = controlOracle (lifted U F) := by
  let V := controlOracle (parallelOracle (J := Bool) U)
  have hv : V ∈ Matrix.unitaryGroup _ ℂ := controlOracle_unitary (parallelOracle_unitary hu)
  have he : oracle U = parallelOracle (J := Bool) V := by
    rw [parallelOracle_eq_kronecker]; rfl
  simp only [shift,evaluate,instructionMatrix,Matrix.mul_one,he]
  rw [← Matrix.mul_assoc (parallelOracle V)ᴴ,control_conjugate hv,controlOracle_mul]
  rfl

end Qatlib.Papers.RepeatedLind23.MainResults.Direct
