/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.BitGates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Right-to-left operator order and the verbal gate list in Section 3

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
namespace Order

/-- The chronological reading of the prose list would act on the prepared
state with the source phase first. -/
def prose {I : Type} [DecidableEq I] [Fintype I] (U : Matrix I I ℂ) (s t : I) :=
  U*sourcePhaseShift (Projector {t})*Uᴴ*sourcePhaseShift (Projector {s})*U

private theorem skip {I : Type} [Fintype I] [DecidableEq I]
    (x : I) (v : QState I) (h : v x=0) : sourcePhaseShift (Projector {x}) *ᵥ v = v := by
  funext i
  by_cases hi : i=x
  · simp [phase_on,hi,h]
  simp [phase_on,hi]

/-- If the target differs from the source and the source component is
absent after preparation, both chronologically listed phases do nothing. -/
theorem unchanged {I : Type} [Fintype I] [DecidableEq I] {U : Matrix I I ℂ} {s t : I}
    (hu : U ∈ unitaryGroup I ℂ) (hne : t ≠ s) (h : (U *ᵥ Ket s) s=0) :
    prose U s t *ᵥ Ket s = U *ᵥ Ket s := by
  have hm : Uᴴ*U = 1 := hu.1
  rw [prose,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,skip _ _ h,← Matrix.mulVec_mulVec,
    show Uᴴ *ᵥ (U *ᵥ Ket s) = (Uᴴ*U) *ᵥ Ket s by rw [Matrix.mulVec_mulVec],
    hm,one_mulVec,← Matrix.mulVec_mulVec,skip _ _ (by simp [Ket,hne])]

/-- A two-bit input with support split evenly across the two states whose first bit is set. -/
def exampleGate : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  wire (Equiv.swap false true) ⊗ₖ Bits.flat

/-- The two-bit test uses a bit swap in parallel with the balanced splitter. -/
theorem example_unitary : exampleGate ∈ unitaryGroup (Bool × Bool) ℂ :=
  Bits.parallel (wire_unitary _) Bits.flat_unitary

private theorem first (b : Bool) :
    (exampleGate *ᵥ Ket (false,false)) (b,false) = if b then ((Real.sqrt 2:ℂ)⁻¹) else 0 := by
  change ApplyGate exampleGate _ _ = _
  rw [applyGate_eq_mulVec_ket,exampleGate,kroneckerMap_apply]
  have h : wire (Equiv.swap false true) b false = Ket true b := by
    rw [← applyGate_eq_mulVec_ket (wire (Equiv.swap false true)) false b,ApplyGate,
      wire_ket,Equiv.swap_apply_left]
  cases b <;> simp [h,Bits.flat,Bits.splitter,Ket]

/-- The initial marked probability is a half. -/
theorem first_half :
    MeasureProb (exampleGate *ᵥ Ket (false,false)) {(true,false)} = 1/2 := by
  rw [MeasureProb,Finset.sum_singleton,BornProb,first,ite_eq_left rfl,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),inv_pow,
    Real.sq_sqrt (by norm_num),one_div]

/-- Reading the prose as a time order leaves the probability at one half.
The displayed product acting right to left instead produces seven eighths. -/
theorem order_test :
    MeasureProb (prose exampleGate (false,false) (true,false) *ᵥ Ket (false,false))
        {(true,false)} = 1/2 ∧
    MeasureProb (fixedPointStep exampleGate (Projector {(true,false)}) (false,false) *ᵥ
        Ket (false,false)) {(true,false)} = 7/8 := by
  constructor
  · rw [unchanged example_unitary (by decide) (first false),first_half]
  rw [← projectiveBranchMass_projector]
  have h := one_step_success_eq_one_sub_cube _ _ (false,false) example_unitary
    (projector_isOrthogonalProjector {(true,false)}) (1/2)
    (by rw [projectiveBranchMass_projector,first_half];norm_num)
  rw [h]
  norm_num

end Order

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
