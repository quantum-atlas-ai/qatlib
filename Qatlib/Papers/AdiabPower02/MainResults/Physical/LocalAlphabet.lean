/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.ReversibleNetwork
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.FixedStep
public import Qatlib.Concepts.Algebraic.Fourier.QftPreparation.LocalQFTImplementation
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A fixed finite alphabet of gates on data and work wires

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

open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open scoped Kronecker

/-- The three instruction types, with four fixed truth tables or unitary blocks.
The sign selects the fixed phase or its inverse. -/
inductive Gate (n m : ℕ) where
  /-- One-wire Hadamard on the data register. -/
  | had (i : Fin n)
  /-- XOR the NAND of two controls into a work bit. -/
  | nand (g : Nand n m)
  /-- Apply a fixed phase on a single work wire. -/
  | phase (i : Fin m) (negative : Bool)

/-- Extend an operator on the data by identity on every work bit. -/
def extend (m : ℕ) (A : Matrix (Reg n) (Reg n) ℂ) :=
  A ⊗ₖ (1 : Matrix (Reg m) (Reg m) ℂ)

/-- The two available phase angles, measured in turns. -/
def signed (neg : Bool) : ℝ := if neg then -alpha else alpha

/-- Matrix semantics on the full space. No clean-work precondition. -/
def matrix : Gate n m → Matrix (Basis n m) (Basis n m) ℂ
  | .had i => extend m (localGateMatrix (.h i))
  | .nand g => permMatrix g.toggle
  | .phase i neg => diagonal (fun v => if v.2 i then turn (signed neg) else 1)

/-- The execution order is left to right in the list. -/
def execute : List (Gate n m) → Matrix (Basis n m) (Basis n m) ℂ
  | [] => 1
  | g :: p => execute p * matrix g

/-- Concatenate two physical gate sequences. -/
theorem append (p q : List (Gate n m)) : execute (p ++ q) = execute q * execute p := by
  induction p with
  | nil => simp [execute]
  | cons g p ih => rw [List.cons_append,execute,ih,execute,mul_assoc]

/-- Untouched work wires preserve unitarity. -/
theorem extend_unitary (m : ℕ) {A : Matrix (Reg n) (Reg n) ℂ}
    (h : A ∈ unitaryGroup (Reg n) ℂ) : extend m A ∈ unitaryGroup (Basis n m) ℂ := by
  rw [mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose] at h ⊢
  rw [extend,conjTranspose_kronecker,← mul_kronecker_mul,h,
    conjTranspose_one,one_mul,one_kronecker_one]

/-- Every instruction is unitary on all inputs, including arbitrary superpositions. -/
theorem gate_unitary (g : Gate n m) : matrix g ∈ unitaryGroup (Basis n m) ℂ := by
  cases g with
  | had i => exact extend_unitary m (localGateMatrix_h_unitary n i)
  | nand g => exact permMatrix_unitary g.involutive
  | phase i neg =>
    apply diagonal_mem_unitaryGroup
    intro v
    split
    · exact turn_norm _
    · exact norm_one

/-- Words have physical, unitary semantics. -/
theorem legal (p : List (Gate n m)) : execute p ∈ unitaryGroup (Basis n m) ℂ := by
  induction p with
  | nil => exact (unitaryGroup (Basis n m) ℂ).one_mem
  | cons g p ih => exact (unitaryGroup (Basis n m) ℂ).mul_mem ih (gate_unitary g)

end Gates

end Qatlib.Papers.AdiabPower02.MainResults.Physical
