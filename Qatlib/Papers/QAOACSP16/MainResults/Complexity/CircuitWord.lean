/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Complexity.Preparation
public import Qatlib.Papers.QAOACSP16.MainResults.Complexity.PhaseProgram
public import Qatlib.Papers.QAOACSP16.MainResults.Sampling.Repetition

@[expose] public section

/-!
# A complete one-layer circuit starting at the all-zero state

The per-shot bound includes the input Hadamards, the reversible
parity computation, its inverse and every mixer rotation. Circuit
probabilities agree at each outcome with the finite law used for
the input and conditional repetition bounds.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Complexity.Gates

open Matrix Readout Trial
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Papers.QAOAOrig14.MainResults
open Qatlib.Foundations.QueryWordCore.Circuit

variable {V P : Type} [DecidableEq V] [Fintype V] [Fintype P] {m k : ℕ}
variable (A : Drive V P m) (ω : Fin m → P) (β γ : ℝ)

/-- Program for one shot, in chronological order. -/
def program := prepare Finset.univ.toList ++
  (costWord A ω γ (List.finRange m) ++ mixerWord β Finset.univ)

/-- The concrete gate word is unitary on the entire register and
prepares the intended state from zeros. -/
theorem implements :
    ∃ M, Implements Finset.univ (program A ω β γ) M (2*Fintype.card V + phaseSize A) ∧
      M *ᵥ zero V = state (OneStep.single β) (OneStep.single γ) (A.cost ω) := by
  obtain ⟨H,hH,he⟩ := prepare_all V
  have h := hH.append ((phase_spec A ω γ).append (mixerWord_spec β Finset.univ))
  rw [Finset.card_univ,show Fintype.card V + (phaseSize A + Fintype.card V) =
    2*Fintype.card V + phaseSize A by omega] at h
  refine ⟨_,h,?_⟩
  rw [← Matrix.mulVec_mulVec,he,state,circuit,circuit,Matrix.one_mul]
  rfl

/-- The actual computational-basis measurement has the shot law
used by the algorithm for every possible output string. -/
theorem measured (x : V → Bool) :
    ‖Run 1 (program A ω β γ) (zero V) x‖^2 =
      (shots (A.cost ω) β γ).prob x := by
  obtain ⟨M,hM,he⟩ := implements A ω β γ
  rw [hM.run,he]
  rfl

/-- Linear gate count, with only one- and two-site unitaries, no
extra workspace qubits and no calls to a quantum oracle. -/
theorem resources (hw : ∀ i, (A.support i).card ≤ k) :
    let W := program A ω β γ
    IsUnitaryCircuit W ∧ QueryCount W = 0 ∧
      GateCount W ≤ 2*Fintype.card V + m*(2*k-1) ∧
      ∀ U, Step.gate U ∈ W → ∃ S : Finset V, S.card ≤ 2 ∧ ActsOn S U := by
  obtain ⟨M,hM,_⟩ := implements A ω β γ
  refine ⟨hM.unitary,hM.queries,hM.gates.trans_le (Nat.add_le_add_left (size_le A hw) _),?_⟩
  intro U hu
  obtain ⟨S,_,hc,ha⟩ := hM.support U hu
  exact ⟨S,hc,ha⟩

end Qatlib.Papers.QAOACSP16.MainResults.Complexity.Gates
