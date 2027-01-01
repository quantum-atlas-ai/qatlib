/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Synthesis.CircuitExport.Semantics
public import Qatlib.Papers.AdiabaticFail05.MainResults.IndependentEvolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Products of one-site coordinate changes on the whole register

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

/-- Matrix multiplication factors by wire, including the empty register. -/
theorem multiply (n : ℕ) (U V : Matrix Bool Bool ℂ) :
    tensorPower n (U * V) = tensorPower n U * tensorPower n V := by
  ext x y
  simp only [tensorPower, Matrix.of_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- The tensor of identities acts as the identity on every computational basis string. -/
theorem identity (n : ℕ) : tensorPower n 1 = 1 := by
  ext x y
  simp only [tensorPower, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.prod_ite_zero]
  simp [funext_iff]

/-- Adjoint and register formation commute. -/
theorem adjoint (n : ℕ) (U : Matrix Bool Bool ℂ) :
    (tensorPower n U)ᴴ = tensorPower n Uᴴ := by
  ext x y
  simp only [tensorPower, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, map_prod]

/-- A local unitary diagonalizer gives a unitary change of basis on all 2ⁿ states. -/
theorem unitary (n : ℕ) {U : Matrix Bool Bool ℂ} (hU : U ∈ Matrix.unitaryGroup Bool ℂ) :
    tensorPower n U ∈ Matrix.unitaryGroup (Reg n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU ⊢
  rw [adjoint, ← multiply, hU, identity]

/-- A single matrix entry after changing one wire of the row label. -/
theorem substitute (U : Matrix Bool Bool ℂ) (x y : Reg n) (i : Fin n) (b : Bool) :
    tensorPower n U (Function.update x i b) y =
      (∏ j ∈ Finset.univ.erase i, U (x j) (y j)) * U b (y i) := by
  simp only [tensorPower, Matrix.of_apply]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

end Hamming

end Qatlib.Papers.AdiabPower02.MainResults.Physical
