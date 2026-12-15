/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DiscreteClock22.MainResults.ClockJointLCU
public import Qatlib.Concepts.Dynamics.Evolution.CoherentSim.CoherentOAA.ScaleEightCoherentAmplification
public import Qatlib.Concepts.Execution.Machines.LocalMachine.LocalTransport.ControlledQueryCircuit
public import Qatlib.Concepts.Dynamics.StateDynamics.CopyEvolution.Discriminate.ParallelQSVT
public import Qatlib.Concepts.Execution.Programs.Execution.WorkspaceCP.ProjectedUnitaryEncoding
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge
public import Qatlib.Concepts.Linear.Transforms.QspSimulation.Achievability.ComputedSignalConsumers
public import Qatlib.Concepts.Linear.Transforms.QsvtCore.HamiltonianSim.HermitianEvolutionLipschitzGily
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Counted simulation using the joint clock encoding

In the query model of [DiscreteClock22], Section 5.2, the clock Hamiltonian
is accessed through its PREP–SELECT–UNPREP product. A segmented signal
processing word consumes that very product. The estimate combines the
block-encoding rounding with the clean-workspace error of the compiled
word, and counts the calls including coherent amplification.
-/

set_option autoImplicit false

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.JacobiAnger
open Qatlib.Concepts.QsvtCore.HamiltonianSim (hermitianEvolutionLipschitz_answer)
open Qatlib.Concepts.ReferenceError.RefTraceError (l2_norm_mulVec_fromVec_le)
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

namespace Qatlib.Papers.DiscreteClock22.MainResults

private theorem clock_diag_herm {C : Type} [DecidableEq C] (w : C → ℝ) :
    (Matrix.diagonal (fun k => (w k : ℂ))).IsHermitian := by
  classical
  change (Matrix.diagonal (fun k => (w k : ℂ)))ᴴ = _
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext k
  exact Complex.conj_ofReal _

private theorem sign_herm {N : ℕ} [NeZero N] (δ : ℝ) (w : ZMod N → ℝ) (l : ℕ) :
    (clockSignGate δ w l).IsHermitian :=
  clock_diag_herm (fun k => (if w k < 0 then -1 else 1) * thresholdSign ⌊|w k| / δ⌋₊ l)

private theorem kron_herm {A B : Type} {F : Matrix A A ℂ} {G : Matrix B B ℂ}
    (hF : F.IsHermitian) (hG : G.IsHermitian) : (F ⊗ₖ G).IsHermitian := by
  change (F ⊗ₖ G)ᴴ = _
  rw [Matrix.conjTranspose_kronecker, hF.eq, hG.eq]

private theorem sel_herm {N : ℕ} [NeZero N] {I S : Type} [DecidableEq S]
    (α : I → ZMod N → ℝ) (U : I → Matrix S S ℂ) (hU : ∀ i, (U i).IsHermitian)
    (K : I → ℕ) (L J : ℕ) (δ γ T : ℝ) (l : ClockChoice K L) :
    (clockJointSel α U K L J δ γ T l).IsHermitian := by
  cases l with
  | inl i => exact kron_herm (hU i.1) (sign_herm δ _ i.2.val)
  | inr l =>
    apply kron_herm Matrix.isHermitian_one
    let D := clockSignGate γ (clockCutoff (N := N) J (T / (N : ℝ))) l.val
    let F : Matrix (ZMod N) (ZMod N) ℂ := zmodQFTGate
    change (Fᴴ * D * F)ᴴ = Fᴴ * D * F
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (sign_herm γ _ l.val).eq, Matrix.mul_assoc]

/-- The exact compiled word for the joint clock encoding returns the clean
workspace with the expected Hamiltonian evolution, up to the fixed-point
word tolerance and the two comparator errors. Each counted call accesses
the actual controlled joint block encoding or its adjoint. -/
theorem clock_query_word {N : ℕ} [NeZero N] {I S : Type} [Fintype I]
    [Fintype S] [DecidableEq S] (α : I → ZMod N → ℝ) (U : I → Matrix S S ℂ)
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup S ℂ) (hUH : ∀ i, (U i).IsHermitian)
    (K : I → ℕ) (L J : ℕ) [DecidableEq (ClockChoice K L)] (l₀ : ClockChoice K L) {δ γ T : ℝ}
    (hδ : 0 < δ) (hγ : 0 < γ) (hT : 0 < T)
    (hK : ∀ i j, |α i j| ≤ δ * (K i : ℝ)) (hL : 2 * Real.pi * (J : ℝ) / T ≤ γ * (L : ℝ))
    (hH : (clockJointOp α U J T).IsHermitian) (t : ℚ) (k : ℕ)
    (ht : (t : ℝ) = coefficientMass (clockJointCoef K L δ γ) * T) :
    let F := prepareLift (I := S × ZMod N) (Ket l₀)
    let B := coefficientLCUUnitary (clockJointCoef K L δ γ) (clockJointSel α U K L J δ γ T) l₀
    let R := scaleEightFrame (hamiltonianFrame F)
    let Q := TensorGate (1 : Matrix Bool Bool ℂ) (controlOracle (parallelOracle (J := Bool) B))
    let word := computedSignalWord F t k
    WellFormedAdjointCircuit word ∧
      adjointQueryCount word = computedSignalSegments t * (27 * (4 * computedSignalCutoff t k + 1)) ∧
      adjointGateCount word = computedSignalSegments t * (27 * (4 * computedSignalCutoff t k + 6) + 79) ∧
      ∀ ψ : QState (S × ZMod N),
        ‖toEuclidean_fromVec (evaluate Q word *ᵥ (R *ᵥ ψ) -
          R *ᵥ (HamiltonianEvolution (clockJointOp α U J T) T *ᵥ ψ))‖ ≤
        ((1 / 2 : ℝ) ^ k + T * ((Fintype.card I : ℝ) * (2 * δ) + 2 * γ)) *
          ‖toEuclidean_fromVec ψ‖ := by
  dsimp only
  let c := clockJointCoef K L δ γ
  let V := clockJointSel α U K L J δ γ T
  let F := prepareLift (I := S × ZMod N) (Ket l₀)
  let B := coefficientLCUUnitary c V l₀
  let A := compress F B F
  let R := scaleEightFrame (hamiltonianFrame F)
  let Q := TensorGate (1 : Matrix Bool Bool ℂ) (controlOracle (parallelOracle (J := Bool) B))
  let W := evaluate Q (computedSignalWord F t k)
  let H := clockJointOp α U J T
  let err := (Fintype.card I : ℝ) * (2 * δ) + 2 * γ
  let m := coefficientMass c
  have he : BlockEncoding H B F F m err := by
    change BlockEncoding H B F F (coefficientMass (clockJointCoef K L δ γ)) err
    rw [joint_coef_mass K L hδ hγ]
    exact joint_encoding α U hU K L J l₀ hδ hγ hT hK hL
  have hA : A.IsHermitian := by
    change (compress F B F).IsHermitian
    rw [coefficientLCUUnitary_compress c V l₀ he.normalization_pos]
    change (∑ l, (c l / (m : ℂ)) • V l)ᴴ = _
    rw [Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro l _
    have hv := sel_herm α U hUH K L J δ γ T l
    rw [Matrix.conjTranspose_smul, hv.eq]
    cases l <;> simp [m, V, c, clockJointCoef]
  have hp : ProjectedUnitaryEncoding A B F F :=
    ⟨he.unitary, he.left_isometry, he.right_isometry, rfl⟩
  have hscaled : (m • A).IsHermitian := hA.smul (R := ℝ) (IsSelfAdjoint.all _)
  have hs : HamiltonianEvolution A (t : ℝ) = HamiltonianEvolution (m • A) T := by
    unfold HamiltonianEvolution
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, ht, Complex.ofReal_mul]
    congr 2
    change -Complex.I * ((m : ℂ) * (T : ℂ)) = -Complex.I * (T : ℂ) * (m : ℂ)
    rw [mul_comm (m : ℂ) (T : ℂ), ← mul_assoc]
  have hround : ‖HamiltonianEvolution A (t : ℝ) - HamiltonianEvolution H T‖ ≤ T * err := by
    rw [hs]
    have hm : ‖m • A - H‖ ≤ err := by
      rw [norm_sub_rev]
      exact he.error_le
    simpa only [abs_of_pos hT] using
      (hermitianEvolutionLipschitz_answer _ _ _ hscaled hH T).trans
        (mul_le_mul_of_nonneg_left hm (abs_nonneg T))
  obtain ⟨hWF, hq, hg, hread⟩ := computed_signal_full_segmented_program_and_cost _ _ A B F t k hA hp
  refine ⟨hWF, hq, hg, ?_⟩
  intro ψ
  have hphase := computed_signal_phase_packets_and_body _ _ A B F t k hA hp
  have hR : IsIsometry R := scaleEightFrame_isometry _ hphase.2.2.1.right_isometry
  have hv := l2_norm_mulVec_fromVec_le (HamiltonianEvolution A (t : ℝ) - HamiltonianEvolution H T) ψ
  have hsplit : W *ᵥ (R *ᵥ ψ) - R *ᵥ (HamiltonianEvolution H T *ᵥ ψ) =
      (W *ᵥ (R *ᵥ ψ) - R *ᵥ (HamiltonianEvolution A (t : ℝ) *ᵥ ψ)) +
        R *ᵥ ((HamiltonianEvolution A (t : ℝ) - HamiltonianEvolution H T) *ᵥ ψ) := by
    rw [Matrix.sub_mulVec, Matrix.mulVec_sub]
    abel
  change ‖toEuclidean_fromVec (W *ᵥ (R *ᵥ ψ) - R *ᵥ (HamiltonianEvolution H T *ᵥ ψ))‖ ≤ _
  rw [hsplit, computed_signal_wrap_add]
  apply (norm_add_le _ _).trans
  rw [isometry_mulVec_norm hR]
  exact (add_le_add (hread ψ) (hv.trans (mul_le_mul_of_nonneg_right hround (norm_nonneg _)))).trans_eq
    (add_mul _ _ _).symm

end Qatlib.Papers.DiscreteClock22.MainResults
