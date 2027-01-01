/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.WirePhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A counted sequence of phases on arbitrary output taps

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator
variable {n m r k b : ℕ} {T δ ε a s t : ℝ}


namespace Gates

/-- Apply the phase instructions to selected output taps. -/
def onBits (p : Network n m b) (z : Fin b → ℤ) : List (Fin b) → List (Gate n m)
  | [] => []
  | i :: rest => repeatPhase n (p.output i) (z i) ++ onBits p z rest

/-- Bit-dependent contribution to the angle of the implemented data block. -/
def contribution (z : Fin b → ℤ) (y : Reg b) (i : Fin b) :=
  if y i then (z i:ℝ)*alpha else 0

/-- Any sublist of bit phases is diagonal, so intermediate garbage is unchanged. -/
theorem on_bits (p : Network n m b) (z : Fin b → ℤ) (v : Basis n m)
    (S : List (Fin b)) :
    execute (onBits p z S) *ᵥ column v =
      turn ((S.map (contribution z (fun i => v.2 (p.output i)))).sum) • column v := by
  have h0 : turn 0 = 1 := by simpa using turn_int 0
  induction S with
  | nil => simp [execute,onBits,h0]
  | cons i S ih =>
    rw [onBits,append,← mulVec_mulVec,rotate,mulVec_smul,ih,smul_smul,List.map_cons,
      List.sum_cons,turn_add]
    cases h : v.2 (p.output i) <;> simp [contribution,h,h0]

/-- Repeated phase synthesis on b wires is charged b times. -/
theorem length_bits (p : Network n m b) (z : Fin b → ℤ)
    (hz : ∀ i, (z i).natAbs ≤ k) (S : List (Fin b)) :
    (onBits p z S).length ≤ S.length*k := by
  induction S with
  | nil => simp [onBits]
  | cons i S ih =>
    rw [onBits,List.length_append,length_repeat,List.length_cons,Nat.add_mul,one_mul,add_comm]
    exact Nat.add_le_add ih (hz i)

/-- The physical sequence computes, phases, then reverses the computation. -/
def gadget (p : Network n m b) (z : Fin b → ℤ) : List (Gate n m) :=
  p.program.map Gate.nand ++ onBits p z (List.finRange b) ++ p.program.reverse.map Gate.nand

/-- The uncomputation pass counts as a second full Boolean evaluation. -/
theorem cost_gadget (p : Network n m b) (z : Fin b → ℤ)
    (hz : ∀ i, (z i).natAbs ≤ k) :
    (gadget p z).length ≤ 2*p.program.length + b*k := by
  have h := length_bits p z hz (List.finRange b)
  rw [List.length_finRange] at h
  simp only [gadget,List.length_append,List.length_map,List.length_reverse]
  omega

/-- The complex coefficient produced by the hardware sequence. -/
def output (z : Fin b → ℤ) (y : Reg b) := turn (∑ i, contribution z y i)

/-- The computed register, including all garbage, is returned to zero.
The remaining phase depends only on the classical answer bits. -/
theorem restored (p : Network n m b) (z : Fin b → ℤ) (x : Reg n) :
    execute (gadget p z) *ᵥ column (start m x) =
      output z (p.bits x) • column (start m x) := by
  rw [gadget,append,append,← mulVec_mulVec,← mulVec_mulVec,compute,on_bits,mulVec_smul,
    compute,backward,← List.ofFn_eq_map,List.sum_ofFn]
  simp only [Network.readout,output]

end Gates

end Qatlib.Papers.AdiabPower02.MainResults.Physical
