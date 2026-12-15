/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.LieStrang.CommutatorProductFormula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Segmented evolution in the DB-DOI compilation

Appendix X, Eqs. (49) and (50) use ordered first-order and grouped
second-order products of actual Hamiltonian evolutions.
-/

set_option autoImplicit false

namespace Qatlib.Papers.GroundDBrak24.MainResults

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped BigOperators Matrix.Norms.L2Operator

/-- Reversing finite indices reverses the resulting source term list. -/
private theorem doi_ofFn_reverse {α : Type} {m : ℕ} (f : Fin m → α) :
    List.ofFn (fun i => f i.rev) = (List.ofFn f).reverse := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    congr 1
    apply Fin.ext
    simp only [Fin.val_rev]
    omega

/-- The shared interpreter uses execution order, so its matrix product is in reverse order. -/
private theorem doi_interpret_reverse {D : ℕ} (xs : List (Operator D × ℕ)) :
    pfInterpret xs = (xs.reverse.map Prod.fst).prod := by
  induction xs with
  | nil => simp [pfInterpret]
  | cons x xs ih =>
    change xs.foldl (fun V y => y.1 * V) (x.1 * 1) = _
    rw [pfInterpret_start, ih, mul_one, List.reverse_cons, List.map_append, List.prod_append]
    simp

/-- The exact ascending matrix order of Eq. (49) has the claimed first-order
global error; the constant is explicit for the given finite family. -/
theorem doi_lie_error (D m M : ℕ) (H : Fin m → Operator D) (t : ℝ)
    (hM : 0 < M) (hH : ∀ j, (H j).IsHermitian) :
    ‖((List.ofFn (fun j => HamiltonianEvolution (H j) (t/M))).prod)^M -
        HamiltonianEvolution (∑ j, H j) t‖ ≤
      t^2 / (2*M) * pfCommutatorSum (fun j => H j.rev) := by
  let K : Fin m → Operator D := fun j => H j.rev
  have hsum : (∑ j, K j) = ∑ j, H j := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin m)) H
  have h := product_formula_finite_family_segmented D m M K t hM (fun j => hH j.rev)
  rw [hsum, pfFamily, pfFamilyWord, pfInterpret_repeat, doi_interpret_reverse] at h
  rw [List.map_reverse, List.map_ofFn] at h
  change ‖(List.ofFn (fun j => HamiltonianEvolution (H j.rev) (t/M))).reverse.prod^M -
      HamiltonianEvolution (∑ j, H j) t‖ ≤ _ at h
  rw [doi_ofFn_reverse (fun j : Fin m => HamiltonianEvolution (H j) (t/M)),
    List.reverse_reverse] at h
  exact h

/-- The three factors of Eq. (50), with half-time odd groups around a
full-time even group, have the stated second-order global error. -/
theorem doi_strang_error (D M : ℕ) (odd even : Operator D) (t : ℝ)
    (hM : 0 < M) (hOdd : odd.IsHermitian) (hEven : even.IsHermitian) :
    ‖(HamiltonianEvolution odd (t/(2*M)) * HamiltonianEvolution even (t/M) *
        HamiltonianEvolution odd (t/(2*M)))^M -
        HamiltonianEvolution (odd+even) t‖ ≤
      (|t|^3 / (M : ℝ)^2) *
        (‖pfComm even (pfComm even odd)‖ / 12 + ‖pfComm odd (pfComm odd even)‖ / 24) := by
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast hM
  have htime : t / (2 * (M : ℝ)) = (t / M) / 2 := by ring
  have hu : pfStrang odd even (t/M) ∈ Matrix.unitaryGroup (Fin D) ℂ := by
    unfold pfStrang
    exact (Matrix.unitaryGroup _ _).mul_mem
      ((Matrix.unitaryGroup _ _).mul_mem (hamiltonianEvolution_unitary hOdd _)
        (hamiltonianEvolution_unitary hEven _)) (hamiltonianEvolution_unitary hOdd _)
  have hv : HamiltonianEvolution (odd+even) (t/M) ∈ Matrix.unitaryGroup (Fin D) ℂ :=
    hamiltonianEvolution_unitary (hOdd.add hEven) _
  have hp : (HamiltonianEvolution (odd+even) (t/M))^M = HamiltonianEvolution (odd+even) t := by
    rw [pf_evolution_pow]
    congr 1
    field_simp
  rw [htime, ← pfStrang, ← hp]
  refine (pf_unitary_power_error _ _ hu hv M).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (product_formula_strang_nested_commutator D odd even (t/M) hOdd hEven) hMpos.le).trans_eq ?_
  rw [abs_div, abs_of_pos hMpos]
  field_simp

end Qatlib.Papers.GroundDBrak24.MainResults
