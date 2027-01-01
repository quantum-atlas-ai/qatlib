/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Kick
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An inverse query and gates on the unmodified data register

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
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open scoped Kronecker
variable {I : Type} [DecidableEq I] [Fintype I]

/-- Inverse calls subtract modulo six. The same ancilla effects the
conjugate phase without a second state preparation. -/
theorem inverse_kick (S : Finset I) (v : QState I) :
    (sixOracle S)ᴴ *ᵥ loaded v = loaded ((sourcePhaseShift (Projector S))ᴴ *ᵥ v) := by
  have hp : sourcePhaseShift (Projector S) ∈ Matrix.unitaryGroup I ℂ :=
    LCUFixedPoint.phase_unitary (projector_isOrthogonalProjector S)
  have ht : sourcePhaseShift (Projector S)*(sourcePhaseShift (Projector S))ᴴ = 1 := hp.2
  have hs : (sixOracle S)ᴴ*sixOracle S = 1 := (six_unitary S).1
  have h := kick S ((sourcePhaseShift (Projector S))ᴴ *ᵥ v)
  rw [Matrix.mulVec_mulVec,ht,one_mulVec] at h
  rw [← h,Matrix.mulVec_mulVec,hs,one_mulVec]

/-- Apply an arbitrary data gate and leave the entire clock register unchanged. -/
def beside (V : Matrix I I ℂ) : Matrix (I × Fin 6) (I × Fin 6) ℂ :=
  V ⊗ₖ (1 : Matrix (Fin 6) (Fin 6) ℂ)

omit [Fintype I] [DecidableEq I] in
/-- Lifting commutes with taking the actual adjoint. -/
theorem beside_adjoint (V : Matrix I I ℂ) : (beside V)ᴴ = beside Vᴴ := by
  rw [beside,conjTranspose_kronecker,conjTranspose_one,beside]

/-- Data unitaries stay unitary on every ancilla input. -/
theorem beside_unitary {V : Matrix I I ℂ} (h : V ∈ Matrix.unitaryGroup I ℂ) :
    beside V ∈ Matrix.unitaryGroup (I × Fin 6) ℂ := by
  have hv : Vᴴ*V = 1 := h.1
  rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose,beside_adjoint,
    beside,beside,← mul_kronecker_mul,hv,one_mul,one_kronecker_one]

omit [DecidableEq I] in
/-- An independent data gate preserves the reusable form. -/
theorem beside_action (V : Matrix I I ℂ) (v : QState I) :
    beside V *ᵥ loaded v = loaded (V *ᵥ v) := by
  funext ⟨i,b⟩
  simp only [beside,mulVec,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,
    loaded,Matrix.one_apply,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,sum_ite_eq,
    ite_eq_left (Finset.mem_univ _),sum_mul,mul_assoc]

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
