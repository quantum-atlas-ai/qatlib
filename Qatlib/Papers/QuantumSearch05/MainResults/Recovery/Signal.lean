/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Protocol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Coherent one-flip support and exact syndrome success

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
namespace Parity
variable {n : ℕ}
variable {m : Reg n} {C : Matrix (Packet n) (Packet n) ℂ}

/-- The transmitted column entering the receiver, with parity already decoded. -/
def initial (m : Reg n) (C : Matrix (Packet n) (Packet n) ℂ) :=
  forward m C *ᵥ Ket (start n)

/-- State after the three traversals. All occurrences use the same unitary. -/
def finalState (m : Reg n) (C : Matrix (Packet n) (Packet n) ℂ) :=
  protocol m C *ᵥ Ket (start n)

/-- Single-pass probability of an odd check. -/
def missed (m : Reg n) (C : Matrix (Packet n) (Packet n) ℂ) :=
  1 - MeasureProb (initial m C) (clean n)

/-- Arbitrary coherent amplitudes on the correct transmitted word and the
single flips. The check wire may itself have flipped. -/
def OneFlip (m : Reg n) (C : Matrix (Packet n) (Packet n) ℂ) : Prop :=
  ∀ p, (C *ᵥ Ket (code m)) p ≠ 0 →
    p=code m ∨ p=(m,!(parity m)) ∨ ∃ i, p=(flip m i,parity m)

/-- A wrong message with an even check has zero amplitude under one-flip support. -/
theorem OneFlip.no_false_accept (h : OneFlip m C) {p : Packet n}
    (hp : p ∈ clean n) (hw : p ∈ wrong m) : initial m C p = 0 := by
  rw [initial,channel_column,wire_apply]
  by_contra hne
  have hr : generator n ((generator n).symm p) = p := Equiv.apply_symm_apply _ _
  rcases h _ hne with he|he|⟨i,he⟩
  · rw [he,decode] at hr
    rw [← hr] at hw
    simp [wrong] at hw
  · rw [he] at hr
    exact (detect m).2.1 (hr.symm ▸ hp)
  rw [he] at hr
  exact (detect m).2.2 i (hr.symm ▸ hp)

/-- The syndrome test is cubically improved even without restricting
the input column to correct and one-flip words. -/
theorem syndrome (hc : C ∈ unitaryGroup (Packet n) ℂ) (m : Reg n) :
    1-MeasureProb (finalState m C) (clean n) = missed m C ^ 3 := by
  have hp := projector_isOrthogonalProjector (clean n)
  have h : ProjectiveBranchMass (Projector (clean n)) true (initial m C) = 1-missed m C := by
    rw [projectiveBranchMass_projector,missed,sub_sub_cancel]
  have he := one_step_success_eq_one_sub_cube _ _ (start n) (forward_unitary m hc) hp _ h
  rw [projectiveBranchMass_projector] at he
  rw [finalState,protocol_eq,he,sub_sub_cancel]

/-- Exact amplitude on each wrong message is the original amplitude times
a common scalar. This uses the no-false-accept property, beyond the syndrome law. -/
theorem wrong_amplitude (hc : C ∈ unitaryGroup (Packet n) ℂ) (h : OneFlip m C)
    {p : Packet n} (hw : p ∈ wrong m) :
    finalState m C p = (piThird*(missed m C:ℂ))*initial m C p := by
  have hzero : (Projector (clean n) *ᵥ initial m C) p = 0 := by
    by_cases hp : p ∈ clean n
    · simp [Projector,mulVec_diagonal,hp,h.no_false_accept hp hw]
    simp [Projector,mulVec_diagonal,hp]
  have he := LCUFixedPoint.step_action (start n) (forward_unitary m hc)
    (projector_isOrthogonalProjector (clean n))
  rw [finalState,protocol_eq,fixedPointStep,he]
  unfold initial at hzero
  simp only [initial,projectiveBranchMass_projector,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,hzero,mul_zero,add_zero,missed,Complex.ofReal_sub,Complex.ofReal_one,piThird]

end Parity

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
