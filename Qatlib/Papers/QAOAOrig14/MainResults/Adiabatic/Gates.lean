/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Product
public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Evolution

@[expose] public section

/-!
# Physical exponentials for each factor of the product formula

The ordering and the negative imaginary phase agree with the original
ket convention of the paper.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic

open scoped InnerProductSpace Topology
open Filter Set Metric

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}


open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open NormedSpace

variable (A B : Matrix ι ι ℂ) (τ s h : ℝ)

private theorem op_exp : op (exp A) = exp (op A) := by
  let +nondep : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp (toEuclideanCLM (𝕜 := ℂ) (n := ι))
    (toEuclideanCLM (𝕜 := ℂ) (n := ι)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional A

/-- A pulse of duration τ times the fractional weight times the mesh
acts by the corresponding exponential on Euclidean kets. -/
theorem gate_op :
    op (evolve (τ*s*h) A) = exp (h • piece (op A) τ s) := by
  rw [evolve,op_exp,real_op,piece]
  congr 1
  unfold op
  rw [map_smul]
  ext x i
  simp [Complex.real_smul]
  ring

/-- One left-endpoint product is exactly a pair of the circuit gates. -/
theorem split_op :
    split (op A) (op B) τ s h = op (evolve (τ*(1-s)*h) A * evolve (τ*s*h) B) := by
  rw [split,← gate_op,← gate_op]
  exact (map_mul (toEuclideanCLM (𝕜 := ℂ) (n := ι)) _ _).symm

/-- Changing the sign of an observable is equivalent to reversing the pulse. -/
theorem evolve_neg :
    evolve τ (-A) = evolve (-τ) A := by
  rw [evolve,evolve,smul_neg,smul_neg,← neg_smul]

/-- A zero pulse acts as the identity on the entire register. -/
theorem idle_gate : evolve 0 A = 1 := by
  simp [evolve]

end Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic
