/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.OneWire
public import Qatlib.Papers.AdiabPower02.MainResults.GateWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The unit Hamming driver in the Walsh basis and in site coordinates

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CircuitExport
open Qatlib.Papers.AdiabaticFail05.MainResults
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
variable {n : ℕ} {s : ℝ}


namespace Hamming

/-- The one-site driver is diagonal in the Hadamard frame. -/
theorem field :
    IndependentBit.fieldBit * Hadamard =
    Hadamard * diagonal (fun b : Bool => ((if b then 1 else 0 : ℝ) : ℂ)) := by
  ext x y
  cases x <;> cases y <;>
    norm_num [IndependentBit.fieldBit, PauliX, permMatrix, Hadamard, Matrix.mul_apply,
      Fintype.sum_bool, Matrix.one_apply] <;> ring

/-- The register Hadamard is its own inverse on all binary strings. -/
theorem walsh (n : ℕ) : HadamardN n * HadamardN n = 1 := by
  change tensorPower n Hadamard * tensorPower n Hadamard = 1
  rw [← multiply, hadamard_mul_self, identity]

/-- The weighted field used for independent evolution is the source Walsh diagonal. -/
theorem initial (n : ℕ) :
    initialHamiltonian (IndependentRegister.cost (n := n)) =
      IndependentRegister.weightedDriver (fun _ => 1) := by
  have he := sum_sites n Hadamard IndependentBit.fieldBit
    (fun b => if b then 1 else 0) field
  change (∑ i, wireGate n i IndependentBit.fieldBit) * HadamardN n =
      HadamardN n * costHamiltonian IndependentRegister.cost at he
  rw [initialHamiltonian, ← he, mul_assoc, walsh, mul_one]
  simp [IndependentRegister.weightedDriver]

/-- Linear interpolation in the paper's endpoint convention, including a general
real cost on the computation basis. -/
def path (f : Reg n → ℝ) (s : ℝ) : Matrix (Reg n) (Reg n) ℂ :=
  ((1-s:ℝ):ℂ) • initialHamiltonian IndependentRegister.cost +
    (s:ℂ) • costHamiltonian f

/-- Specializing both costs to Hamming weight recovers the independent-bit Hamiltonian. -/
theorem original (n : ℕ) (s : ℝ) :
    path IndependentRegister.cost s = IndependentRegister.ham n s := by
  rw [path, initial]
  rfl

/-- The diagonal of an arbitrary cost path differs from the unperturbed diagonal
by exactly s times the cost correction. -/
theorem difference (f : Reg n → ℝ) (s : ℝ) :
    path f s - IndependentRegister.ham n s =
      (s:ℂ) • costHamiltonian (fun x => f x - IndependentRegister.cost x) := by
  rw [← original, path, path, add_sub_add_left_eq_sub, ← smul_sub]
  congr 1
  ext x y
  simp [costHamiltonian, Matrix.diagonal_apply]
  split <;> simp

end Hamming

end Qatlib.Papers.AdiabPower02.MainResults.Physical
