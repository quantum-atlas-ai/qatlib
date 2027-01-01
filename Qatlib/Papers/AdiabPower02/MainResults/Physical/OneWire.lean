/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.Powers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A local eigenvalue equation transported to all product columns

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

/-- A one-site matrix multiplies the selected factor. The identity uses no division
by components and also works when a factor vanishes at an endpoint. -/
theorem row (U A : Matrix Bool Bool ℂ) (i : Fin n) (x y : Reg n) :
    (wireGate n i A * tensorPower n U) x y =
      (∏ j ∈ Finset.univ.erase i, U (x j) (y j)) * (A * U) (x i) (y i) := by
  let e : Bool → Reg n := Function.update x i
  have he : Function.Injective e := by
    intro b c h
    simpa [e] using congrFun h i
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  symm
  apply Fintype.sum_of_injective e he
  · intro z hz
    rw [wireGate_apply]
    split
    next h =>
      refine False.elim (hz ⟨z i, ?_⟩)
      funext j
      by_cases hj : j = i
      · simp [hj, e]
      · simpa [hj, e] using h j hj
    next => simp
  · intro b
    have h : ∀ j : Fin n, j ≠ i → x j = e b j :=
      fun _ hj => (Function.update_of_ne hj b x).symm
    rw [wireGate_apply, ite_eq_left h, show e b = Function.update x i b from rfl,
      Function.update_self, substitute]
    ring

/-- The one-site diagonal multiplies each column by the level selected by its bit. -/
theorem column (U A : Matrix Bool Bool ℂ) (e : Bool → ℝ)
    (hu : A * U = U * diagonal (fun b => (e b : ℂ))) (i : Fin n) (x y : Reg n) :
    (wireGate n i A * tensorPower n U) x y = tensorPower n U x y * (e (y i) : ℂ) := by
  rw [row, hu, Matrix.mul_diagonal]
  simp only [tensorPower, Matrix.of_apply]
  rw [← Finset.prod_erase_mul _ (fun j => U (x j) (y j)) (Finset.mem_univ i), mul_assoc]

/-- Simultaneous diagonalization of the sum of all local terms on the register. -/
theorem sum_sites (n : ℕ) (U A : Matrix Bool Bool ℂ) (e : Bool → ℝ)
    (hu : A * U = U * diagonal (fun b => (e b : ℂ))) :
    (∑ i, wireGate n i A) * tensorPower n U =
      tensorPower n U * diagonal (fun y => ((∑ i, e (y i) : ℝ) : ℂ)) := by
  ext x y
  rw [Finset.sum_mul, Matrix.sum_apply, Matrix.mul_diagonal, Complex.ofReal_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => column U A e hu i x y

end Hamming

end Qatlib.Papers.AdiabPower02.MainResults.Physical
