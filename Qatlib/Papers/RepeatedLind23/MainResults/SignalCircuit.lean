/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SignalDegree
public import Qatlib.Concepts.Linear.Access.BlockEncoding.EncodingCore.PrepareUnitary
public import Qatlib.Concepts.Information.Channels.ReferenceError.RefTraceError.TensorOperatorNorm

@[expose] public section

/-!
# Clean signal processing with a certified query count

The unitary acts on the actual block-encoding register and three auxiliary
bits. The approximation concerns the full framed input, with no successful
postselection premise.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Signal

open Matrix
open scoped Matrix.Norms.L2Operator

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.CopyEvolution.Discriminate
open scoped Kronecker ComplexOrder
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing
open Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

/-- Auxiliary bits of the scale-eight signal construction. -/
abbrev Host (K : Type) := Bool × (Bool × (Bool × K))

/-- The oracle of the amplified instruction sequence. -/
def oracle (U : Matrix H H ℂ) : Matrix (Host H) (Host H) ℂ :=
  TensorGate (1 : Matrix Bool Bool ℂ) (controlOracle (parallelOracle (J := Bool) U))

/-- Initial and final auxiliary state of the compiled circuit. -/
def frame (F : Matrix H I ℂ) : Matrix (Host H) I ℂ :=
  scaleEightFrame (hamiltonianFrame F)

/-- Actual number of controlled block-oracle uses. -/
def calls (s η : ℝ) := 27 * (4 * degree s η + 1)

private theorem base {A : Matrix I I ℂ} {U : Matrix H H ℂ} {F : Matrix H I ℂ}
    (ha : A.IsHermitian) (h : ProjectedUnitaryEncoding A U F F)
    (s : ℝ) {η : ℝ} (he : 0 < η) :
    ∃ cs : List (AdjointStep (Bool × (Bool × H))),
      WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 4 * degree s η + 1 ∧
      adjointGateCount cs = 4 * degree s η + 6 ∧
      BlockEncoding (Qatlib.Concepts.QspSimulation.Achievability.hamiltonianEvolution A s)
        (evaluate (controlOracle (parallelOracle (J := Bool) U)) cs)
        (hamiltonianFrame F) (hamiltonianFrame F) 8 (η ^ 2 / 6750) := by
  let n := degree s η
  obtain ⟨hn,hd,hf,hb,_⟩ := degree_bounds s he
  obtain ⟨bc,zc,bs,zs,hbc,hzc,hlc,hbs,hzs,hls,hp⟩ :=
    hamiltonianTaylor_projectedEncoding ha h s n hd hf
  have hu : ‖A‖ ≤ 1 := by
    rw [← h.encoded]
    exact l2_norm_compress_le_one h.left_isometry h.unitary h.right_isometry
  refine ⟨compileHamiltonian F bc zc bs zs,
    compileHamiltonian_wellFormed h.left_isometry hbc zc hzc hbs zs hzs, ?_, ?_, ?_⟩
  · rw [(counts_compileHamiltonian F bc zc bs zs).1, hlc, hls]
    change 2 * n + (2*n+1) = 4*n+1
    omega
  · rw [(counts_compileHamiltonian F bc zc bs zs).2, hlc, hls]
    change 2 * n + (2*n+1) + 5 = 4*n+6
    omega
  · rw [evaluate_compileHamiltonian]
    refine ⟨hp.unitary,hp.left_isometry,hp.right_isometry,by norm_num,by positivity,?_⟩
    have hs (M : Matrix I I ℂ) : (8 : ℝ) • ((8 : ℂ)⁻¹ • M) = M := by
      ext i j
      norm_num [Matrix.smul_apply,Complex.real_smul]
      ring
    rw [hp.encoded, hs, norm_sub_rev]
    exact (matrix_error A s hu hn hd).trans hb

/-- Count and accuracy of a single amplified word at the explicit degree. -/
theorem compile {A : Matrix I I ℂ} {U : Matrix H H ℂ} {F : Matrix H I ℂ}
    (ha : A.IsHermitian) (h : ProjectedUnitaryEncoding A U F F)
    (s : ℝ) {η : ℝ} (he : 0 < η) :
    ∃ w : List (AdjointStep (Host H)), WellFormedAdjointCircuit w ∧
      adjointQueryCount w = calls s η ∧
      adjointGateCount w = 27 * (4 * degree s η + 6) + 79 ∧
      evaluate (oracle U) w ∈ Matrix.unitaryGroup _ ℂ ∧
      ‖evaluate (oracle U) w * frame F - frame F * HamiltonianEvolution A s‖ ≤ η := by
  obtain ⟨cs,hw,hq,hg,hbe⟩ := base ha h s he
  obtain ⟨hf,h₁,h₂⟩ := scale_eight_three_level_actual_counts _ _ (hamiltonianFrame F) cs
    hbe.right_isometry hw
  have ho := controlOracle_unitary (parallelOracle_unitary (J := Bool) h.unitary)
  refine ⟨_,hf,by rw [h₁,hq,calls],by rw [h₂,hg],?_,?_⟩
  · exact hf.evaluate_unitary (tensorGate_unitary (one_mem _) ho)
  · refine l2_opNorm_le_of_mulVec_le he.le _ ?_
    intro ψ
    have hc := scale_eight_noisy_clean_workspace_bound _ _ _ (hamiltonianFrame F) cs
      (HamiltonianEvolution A s) (η^2/6750) ho hw (hamiltonianEvolution_unitary ha s) hbe ψ
    have hs : Real.sqrt (6750*(η^2/6750)) = η := by
      rw [show (6750 : ℝ) * (η^2/6750) = η^2 by ring, Real.sqrt_sq he.le]
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hs] at hc
    exact hc

end Qatlib.Papers.RepeatedLind23.MainResults.Signal
