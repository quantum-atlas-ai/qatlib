/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Registers
public import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Parity generators and the message modulator of Figure 4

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

/-- A classical data register and the sole check wire. -/
abbrev Packet (n : ℕ) := Reg n × Bool

/-- Initial value of the encoder, including its check bit. -/
def start (n : ℕ) : Packet n := (ZeroStr n,false)

/-- Fold the selected data wires by exclusive or. -/
def check (v : Reg n) (is : List (Fin n)) : Bool :=
  is.foldr (fun i a => a ^^ v i) false

/-- Register parity in the displayed construction. -/
def parity (v : Reg n) := check v (List.finRange n)

/-- Single data-wire inversion, leaving all other wires untouched. -/
def flip (v : Reg n) (i : Fin n) : Reg n := fun j => if j=i then !v j else v j

private theorem unchanged (v : Reg n) (i : Fin n) (is : List (Fin n)) (h : i ∉ is) :
    check (flip v i) is = check v is := by
  induction is with
  | nil => rfl
  | cons j is ih =>
    have hh : i ≠ j ∧ i ∉ is := by simpa only [List.mem_cons,not_or] using h
    simp only [check,List.foldr_cons] at ih ⊢
    rw [ih hh.2,flip,ite_eq_right (Ne.symm hh.1)]

private theorem changed (v : Reg n) (i : Fin n) (is : List (Fin n))
    (h : is.Nodup) (hi : i ∈ is) :
    check (flip v i) is = !(check v is) := by
  induction is with
  | nil => simp at hi
  | cons j is ih =>
    obtain ⟨hx,hd⟩ := List.nodup_cons.mp h
    change (check (flip v i) is ^^ flip v i j) = !(check v is ^^ v j)
    rcases List.mem_cons.mp hi with rfl|ht
    · rw [unchanged v _ _ hx]
      simp [flip]
    by_cases hj : j=i
    · exact False.elim (hx (hj.symm ▸ ht))
    rw [ih hd ht,flip,ite_eq_right hj]
    simp

/-- A single flipped data wire toggles the check value. -/
theorem parity_flip (v : Reg n) (i : Fin n) : parity (flip v i) = !(parity v) :=
  changed v i _ (List.nodup_finRange n) (List.mem_finRange i)

/-- The modulator XORs the requested message on the data wires only. -/
def modulate (m : Reg n) : Equiv.Perm (Packet n) where
  toFun p := (fun i => p.1 i ^^ m i,p.2)
  invFun p := (fun i => p.1 i ^^ m i,p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

/-- The same reversible XOR network is used at both ends of the channel. -/
def generator (n : ℕ) : Equiv.Perm (Packet n) where
  toFun p := (p.1,p.2 ^^ parity p.1)
  invFun p := (p.1,p.2 ^^ parity p.1)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

/-- The codeword placed into the channel. -/
def code (m : Reg n) : Packet n := (m,parity m)

/-- Transmission starts in the codeword for the specified classical message. -/
theorem input (m : Reg n) : generator n (modulate m (start n)) = code m := by
  simp [generator,modulate,start,ZeroStr,code]

/-- An undamaged codeword gives the message and zero syndrome. -/
theorem decode (m : Reg n) : generator n (code m) = (m,false) := by
  simp [generator,code]

end Parity

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
