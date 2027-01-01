/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.Occurrences
public import Qatlib.Concepts.Circuit.Words.QueryWordCore.QueryMachinery.OutputOracle
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The reversible violation oracle on binary query and answer registers

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.QAlgorithms97.MainResults.OracleInterfaces
variable {n m : ℕ}

namespace Queries

/-- Prepare the bit string with the specified support. -/
def address (I : Finset (Fin n)) : Reg n := fun j => decide (j ∈ I)

/-- The support returned by a computational-basis measurement. -/
def ones (x : Reg n) : Finset (Fin n) := Finset.univ.filter (fun j => x j)

/-- Address preparation and measurement are inverse on assignment sets. -/
theorem support_address (I : Finset (Fin n)) : ones (address I) = I := by
  ext j
  simp [ones, address]

/-- Every input bit string is the encoded form of its support. -/
theorem address_support (x : Reg n) : address (ones x) = x := by
  funext j
  simp [address, ones]

/-- Counting failed tests cannot give a negative value or exceed the number of tests. -/
theorem size_bound (p : Fin m → Finset (Fin n) → Bool) (I : Finset (Fin n)) :
    0 ≤ violations p I ∧ violations p I ≤ (m : ℤ) := by
  unfold violations
  constructor
  · exact Finset.sum_nonneg fun j _ => by split <;> norm_num
  calc
    _ ≤ ∑ _j : Fin m, (1 : ℤ) := Finset.sum_le_sum fun _ _ => by split <;> norm_num
    _ = m := by simp

/-- The little-endian binary answer fits the range 0 through m, even when m = 0. -/
def bits (p : Fin m → Finset (Fin n) → Bool) (x : Reg n) : Reg (m.log2 + 1) :=
  fun j => (violations p (ones x)).toNat.testBit j

/-- The chosen width preserves the entire integer reply. -/
theorem read_bits (p : Fin m → Finset (Fin n) → Bool) (x : Reg n) :
    (Nat.ofBits (bits p x) : ℤ) = violations p (ones x) := by
  obtain ⟨hn, hm⟩ := size_bound p (ones x)
  have lt := (Int.toNat_le.mpr hm).trans_lt Nat.lt_log2_self
  unfold bits
  rw [Nat.ofBits_testBit, Nat.mod_eq_of_lt lt, Int.toNat_of_nonneg hn]

/-- The specified reversible extension is a unitary on the full complex register. -/
theorem unitary (p : Fin m → Finset (Fin n) → Bool) :
    outputOracle (bits p) ∈ Matrix.unitaryGroup (Reg n × Reg (m.log2 + 1)) ℂ :=
  outputOracle_unitary _

/-- One matrix call on a clean register gives a deterministic basis reply. -/
theorem clean (p : Fin m → Finset (Fin n) → Bool) (x : Reg n) :
    ApplyGate (outputOracle (bits p)) (Ket (x, fun _ => false)) =
      Ket (x, bits p x) := by
  rw [outputOracle, applyGate_permMatrix_ket (outputXor_involutive _)]
  simp [outputXor]

end Queries

end Qatlib.Papers.AdiabPower02.MainResults.Physical
