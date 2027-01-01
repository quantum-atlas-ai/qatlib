/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Linear gate lists for the two parity passes and message injection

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

/-- CNOT with control i and the parity wire as target. -/
def addBit (i : Fin n) : Equiv.Perm (Packet n) where
  toFun p := (p.1,p.2 ^^ p.1 i)
  invFun p := (p.1,p.2 ^^ p.1 i)
  left_inv := by intro p;simp
  right_inv := by intro p;simp

/-- One message-dependent wire slot. A zero message bit leaves the wire untouched. -/
def writeBit (m : Reg n) (i : Fin n) : Equiv.Perm (Packet n) where
  toFun p := (fun j => if j=i then p.1 j ^^ m j else p.1 j,p.2)
  invFun p := (fun j => if j=i then p.1 j ^^ m j else p.1 j,p.2)
  left_inv := by
    intro p
    refine Prod.ext ?_ rfl
    funext j
    by_cases h : j=i <;> simp [h]
  right_inv := by
    intro p
    refine Prod.ext ?_ rfl
    funext j
    by_cases h : j=i <;> simp [h]

/-- Parity-generator circuit using one CNOT per data wire. -/
def checks (n : ℕ) := (List.finRange n).map (fun i => wire (addBit i))

/-- Message modulator with n one-wire slots. -/
def writes (m : Reg n) := (List.finRange n).map (fun i => wire (writeBit m i))

/-- The parity scan and the modulation list each allocate one slot per data bit. -/
theorem lengths (m : Reg n) : (checks n).length = n ∧ (writes m).length = n := by
  simp [writes,checks]

private theorem add_list (is : List (Fin n)) (p : Packet n) :
    (is.map (fun i => wire (addBit i))).prod *ᵥ Ket p =
      Ket (p.1,p.2 ^^ check p.1 is) := by
  induction is with
  | nil => simp [check]
  | cons i is ih =>
    rw [List.map_cons,List.prod_cons,← Matrix.mulVec_mulVec,ih,wire_ket]
    simp [addBit,check]

private theorem write_list (m : Reg n) (is : List (Fin n)) (hd : is.Nodup) (p : Packet n) :
    (is.map (fun i => wire (writeBit m i))).prod *ᵥ Ket p =
      Ket (fun j => if j ∈ is then p.1 j ^^ m j else p.1 j,p.2) := by
  induction is with
  | nil => simp
  | cons i is ih =>
    have h := List.nodup_cons.mp hd
    rw [List.map_cons,List.prod_cons,← Matrix.mulVec_mulVec,ih h.2,wire_ket]
    apply congrArg Ket
    refine Prod.ext ?_ rfl
    funext j
    by_cases hj : j=i
    · subst j
      simp [writeBit,h.1]
    simp [writeBit,hj]

/-- Equality of full matrices for a scan and its parity permutation. -/
theorem checks_matrix (n : ℕ) : (checks n).prod = wire (generator n) := by
  ext i j : 1
  rw [← applyGate_eq_mulVec_ket (checks n).prod j i,
    ← applyGate_eq_mulVec_ket (wire (generator n)) j i]
  simp only [ApplyGate,checks,add_list,wire_ket]
  rfl

/-- Equality of full matrices for the modulator slots and the message permutation. -/
theorem writes_matrix (m : Reg n) : (writes m).prod = wire (modulate m) := by
  ext i j : 1
  rw [← applyGate_eq_mulVec_ket (writes m).prod j i,
    ← applyGate_eq_mulVec_ket (wire (modulate m)) j i]
  simp only [ApplyGate,writes,write_list m _ (List.nodup_finRange _),List.mem_finRange,
    ite_eq_left (by trivial : True),wire_ket]
  rfl

end Parity

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
