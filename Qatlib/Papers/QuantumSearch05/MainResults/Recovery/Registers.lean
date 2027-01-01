/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.UncertaintyLaw
public import Qatlib.Papers.QuantumSearch05.MainResults.TargetQueryWord
public import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reversible register wiring and selected phase gates

The reference is [Grover2005], [arXiv:quant-ph/0503205v1](https://arxiv.org/abs/quant-ph/0503205v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QuantumSearch05.MainResults.Recovery

open Matrix Finset
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.InstrumentCore.Measurement
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The reversible gate sends the basis state x forward to the basis state e(x). -/
def wire (e : Equiv.Perm I) : Matrix I I ℂ := (e⁻¹).permMatrix ℂ

/-- At an output index the input is read from its unique preimage. -/
theorem wire_apply (e : Equiv.Perm I) (v : QState I) (i : I) :
    (wire e *ᵥ v) i = v (e.symm i) := by
  rw [wire,Matrix.permMatrix_mulVec]
  rfl

/-- Forward action of a gate on a computational basis vector. -/
theorem wire_ket (e : Equiv.Perm I) (j : I) : wire e *ᵥ Ket j = Ket (e j) := by
  funext i
  rw [wire_apply]
  simp only [Ket,Equiv.symm_apply_eq]

omit [Fintype I] in
/-- Uncompute with the inverse permutation. -/
theorem wire_adjoint (e : Equiv.Perm I) : (wire e)ᴴ = wire e⁻¹ := by
  rw [wire,Matrix.conjTranspose_permMatrix,wire]

/-- All register permutations are unitary on the full register. -/
theorem wire_unitary (e : Equiv.Perm I) : wire e ∈ Matrix.unitaryGroup I ℂ := by
  rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose,wire_adjoint]
  simp only [wire,← Matrix.permMatrix_mul]
  simp

/-- Serial application agrees with composition in the order of operation. -/
theorem wire_then (e f : Equiv.Perm I) : wire f*wire e = wire (e.trans f) := by
  change wire f*wire e = wire (f*e)
  rw [wire,wire,wire,← Matrix.permMatrix_mul,_root_.mul_inv_rev]

/-- Coordinate form of the projector-controlled phase. -/
theorem phase_on (S : Finset I) (v : QState I) (i : I) :
    (sourcePhaseShift (Projector S) *ᵥ v) i = if i ∈ S then piThird*v i else v i := by
  rw [sourcePhaseShift,LCUFixedPoint.phase_action,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have h : (Projector S *ᵥ v) i = if i ∈ S then v i else 0 := by
    simp [Projector,mulVec_diagonal]
  rw [h,piThird]
  split <;> ring

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
