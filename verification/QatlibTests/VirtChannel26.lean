/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.VirtChannel26.FullCPTP.AffineProgramming
public import Qatlib.Papers.VirtChannel26.FullCPTP.ExactBellRetrieval
public import Qatlib.Papers.VirtChannel26.FullCPTP.UnitarySectorOptimum
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Qubit consumers for virtual channel programming

The one-copy retriever programs the bit-flip channel and its equal mixture
with the identity. The sector optimum is instantiated at dimension two.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace QatlibTests.VirtChannel26

open Matrix
open Qatlib.Papers.VirtChannel26.FullCPTP Qatlib.Papers.VirtChannel26.FullCPTP
open scoped ComplexOrder Matrix

local notation "Qubit" => Fin 2

/-- The Pauli X matrix that exchanges the computational basis states. -/
private def bitFlipMatrix : Matrix Qubit Qubit ℂ := !![0, 1; 1, 0]

/-- The channel implemented by conjugation with Pauli X. -/
private def bitFlip : MatrixMap Qubit Qubit ℂ := MatrixMap.conj bitFlipMatrix

/-- Conjugation by Pauli X is completely positive and trace-preserving. -/
private theorem bitFlip_cptp : bitFlip ∈ cptpFamily 2 := by
  refine ⟨MatrixMap.conj_isCompletelyPositive _, ?_⟩
  intro X
  change (bitFlipMatrix * X * bitFlipMatrixᴴ).trace = X.trace
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, show bitFlipMatrixᴴ * bitFlipMatrix = 1 from by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [bitFlipMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]]
  rw [Matrix.one_mul]

/-- The source retriever maps the zero basis state to the one basis state
when supplied with the normalized Choi program of the bit-flip channel. -/
example :
    bellRetriever 2
      (kronOp (!![1, 0; 0, 0] : Matrix Qubit Qubit ℂ) (tensorPow (choiProgram bitFlip) 1)) =
      !![0, 0; 0, 1] := by
  rw [bellRetriever_exact 2 (by decide) bitFlip bitFlip_cptp]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bitFlip, bitFlipMatrix, MatrixMap.conj_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- At qubit dimension the same retriever satisfies the HPTP constraints. -/
example : IsHermiticityPreserving (bellRetriever 2) ∧ (bellRetriever 2).IsTracePreserving :=
  bellRetriever_hptp 2 (by decide)

/-- The identity and bit flip form a nonempty two-channel family. -/
private def targets : Set (MatrixMap Qubit Qubit ℂ) := {MatrixMap.id Qubit ℂ, bitFlip}

/-- Both generators of the two-channel family are physical. -/
private theorem targets_cptp : targets ⊆ cptpFamily 2 := by
  intro E hE
  rcases (show E = MatrixMap.id Qubit ℂ ∨ E = bitFlip by simpa [targets] using hE) with rfl | rfl
  · exact ⟨MatrixMap.IsCompletelyPositive.id, MatrixMap.IsTracePreserving.id⟩
  · exact bitFlip_cptp

/-- The true diamond overhead cannot decrease on extending the two-channel
family to all qubit channels, here with one copy of the program. -/
example : hptpOverhead 1 targets ≤ hptpOverhead 1 (cptpFamily 2) :=
  hptpOverhead_mono 1 targets_cptp

/-- The physical affine extension has the same diamond overhead as the
two-channel family. -/
example : hptpOverhead 1 (physicalAffineExtension targets) = hptpOverhead 1 targets :=
  hptpOverhead_physicalAffineExtension targets targets_cptp

/-- The nontrivial equal mixture of identity and bit flip is in the physical
affine extension. -/
private theorem midpoint_mem :
    ((1 / 2 : ℝ) : ℂ) • MatrixMap.id Qubit ℂ + ((1 / 2 : ℝ) : ℂ) • bitFlip ∈
      physicalAffineExtension targets := by
  have hhalf : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := Complex.zero_le_real.mpr (by norm_num)
  refine ⟨MatrixMap.IsCompletelyPositive.add
      (MatrixMap.IsCompletelyPositive.id.smul hhalf)
      (bitFlip_cptp.1.smul hhalf), ?_,
    2, fun _ => 1 / 2, ![MatrixMap.id Qubit ℂ, bitFlip], ?_, ?_, ?_⟩
  · intro ρ
    rw [LinearMap.add_apply, Matrix.trace_add, LinearMap.smul_apply, LinearMap.smul_apply,
      Matrix.trace_smul, Matrix.trace_smul, bitFlip_cptp.2, MatrixMap.IsTracePreserving.id]
    change ((1 / 2 : ℝ) : ℂ) * ρ.trace + ((1 / 2 : ℝ) : ℂ) * ρ.trace = ρ.trace
    have hweights : ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) = 1 := by
      exact_mod_cast (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    rw [← add_mul, hweights, one_mul]
  · norm_num [Fin.sum_univ_two]
  · intro i
    fin_cases i <;> simp [targets]
  · simp [Fin.sum_univ_two]

/-- A retriever for the two generators also programs their equal mixture,
including on a signal with nonzero off-diagonal entries. -/
example :
    let E : MatrixMap Qubit Qubit ℂ :=
      ((1 / 2 : ℝ) : ℂ) • MatrixMap.id Qubit ℂ + ((1 / 2 : ℝ) : ℂ) • bitFlip
    let ρ : Matrix Qubit Qubit ℂ := !![1 / 2, Complex.I / 2; -Complex.I / 2, 1 / 2]
    bellRetriever 2 (kronOp ρ (tensorPow (choiProgram E) 1)) = E ρ :=
  exactRetriever_physicalAffineExtension
    (fun E hE => bellRetriever_exact 2 (by decide) E (targets_cptp hE)) _ midpoint_mem _

/-- In dimension two the sector program attains minimum overhead three. -/
example :
    IsLeast {v : ℝ | ∃ x y, UnitarySectorFeasible 2 x y ∧ v = unitarySectorCost 2 x y} 3 := by
  have hcost : (2 : ℝ) ^ 2 - 1 = 3 := by norm_num
  simpa only [hcost] using unitarySectorCost_isLeast 2 (by norm_num)

end QatlibTests.VirtChannel26
