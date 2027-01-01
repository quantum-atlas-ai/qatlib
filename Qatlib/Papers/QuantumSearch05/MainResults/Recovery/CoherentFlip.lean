/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Guarantee
public import Qatlib.Foundations.Information.States.PureStateMath.QubitRotations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An explicit unitary channel with a coherent single-bit error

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
open Qatlib.Foundations.PureStateMath.QubitRotations

/-- Reversible inversion of one chosen data bit. -/
def invert (i : Fin n) : Equiv.Perm (Packet n) where
  toFun p := (flip p.1 i,p.2)
  invFun p := (flip p.1 i,p.2)
  left_inv := by
    intro p
    refine Prod.ext ?_ rfl
    funext j
    by_cases h : j=i <;> simp [flip,h]
  right_inv := by
    intro p
    refine Prod.ext ?_ rfl
    funext j
    by_cases h : j=i <;> simp [flip,h]

/-- The channel rotates about the one-wire bit inversion, with arbitrary angle. -/
def noisy (i : Fin n) (θ : ℝ) := involRot (wire (invert i)) θ

/-- This is reversible noise with a well-defined inverse on every input. -/
theorem noisy_unitary (i : Fin n) (θ : ℝ) :
    noisy i θ ∈ unitaryGroup (Packet n) ℂ := by
  have hh : (wire (invert i))ᴴ = wire (invert i) := by rw [wire_adjoint]; rfl
  have he : (wire (invert i))ᴴ*wire (invert i) = 1 := (wire_unitary _).1
  rw [hh] at he
  exact involRot_unitary _ hh he _

/-- Actual action on the transmitted column, with no systematic phase approximation. -/
theorem noisy_column (m : Reg n) (i : Fin n) (θ : ℝ) :
    noisy i θ *ᵥ Ket (code m) =
      (Real.cos (θ/2):ℂ) • Ket (code m)+
      (-Complex.I*(Real.sin (θ/2):ℂ)) • Ket (flip m i,parity m) := by
  rw [noisy,involRot,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,one_mulVec,wire_ket]
  rfl

/-- Every encoded word has only an unflipped and a one-flip component. -/
theorem noisy_support (m : Reg n) (i : Fin n) (θ : ℝ) : OneFlip m (noisy i θ) := by
  intro p hp
  rw [noisy_column] at hp
  by_cases h : p=code m
  · exact Or.inl h
  by_cases hs : p=(flip m i,parity m)
  · exact Or.inr (Or.inr ⟨i,hs⟩)
  simp [Ket,h,hs] at hp

/-- The parity operation places the two components in opposite syndrome sectors. -/
theorem noisy_initial (m : Reg n) (i : Fin n) (θ : ℝ) :
    initial m (noisy i θ) =
      (Real.cos (θ/2):ℂ) • Ket (m,false)+
      (-Complex.I*(Real.sin (θ/2):ℂ)) • Ket (flip m i,true) := by
  have hx : generator n (flip m i,parity m) = (flip m i,true) := by
    simp [generator,parity_flip]
  rw [initial,channel_column,noisy_column,mulVec_add,mulVec_smul,mulVec_smul,wire_ket,
    wire_ket,decode,hx]

end Parity

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
