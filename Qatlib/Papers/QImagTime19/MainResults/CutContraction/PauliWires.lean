/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.CutContraction.LocalWeights
public import Qatlib.Papers.QImagTime19.MainResults.Resource.PauliTable

@[expose] public section

/-!
# Product observables in the physical Pauli ordering

The local expectations entering arXiv:1901.07653v3, Eq. (5),
use the selected wires in the same order as the downstream solver.
The identity word outside the selected support is explicit.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.CutContraction

open Finset Matrix LocalSupport LocalFilter
open scoped ComplexConjugate

variable {N L : ℕ} {S : Fin L → Finset (Fin N)}

open Resource.DenseElimination

open Resource.PauliTable Resource.SiteOrder
open Qatlib.Concepts.PauliClifford.PauliBasis
open Qatlib.Concepts.GateVocabulary.GateVocab

/-- The identity insertion for computing the normalization contraction. -/
theorem observable_one (N : ℕ) :
    observable (fun _ : Fin N => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext x y
  rw [observable, Matrix.of_apply, Matrix.one_apply]
  by_cases he : x = y
  · subst y
    simp
  rw [ite_eq_right he]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  exact prod_eq_zero (mem_univ i) (by simp [hi])

/-- Put the local Pauli letters at their physical addresses. -/
def letters (T : Finset (Fin N)) (w : Label T) (i : Fin N) : Matrix Bool Bool ℂ :=
  if h : i ∈ T then pauliBool (w ((numbering T).symm ⟨i,h⟩)) else 1

/-- The final single-site factors produce the full-register observable
used by the local tomography theorem. -/
theorem observable_letters (T : Finset (Fin N)) (w : Label T) :
    observable (letters T w) = lift (splitSites T) (test T w) := by
  ext x y
  rw [observable, Matrix.of_apply, splitSites_apply]
  by_cases he : (fun i : {i // i ∉ T} => x i) = (fun i : {i // i ∉ T} => y i)
  · rw [ite_eq_left he]
    let g (i : Fin N) := letters T w i (x i) (y i)
    calc
      _ = ∏ i ∈ T, g i := by
        refine (prod_subset (subset_univ T) fun i _ hi => ?_).symm
        have h : x i = y i := congrFun he ⟨i,hi⟩
        change letters T w i (x i) (y i) = 1
        rw [h, letters, dite_eq_right hi]
        simp
      _ = ∏ i : T, g i.val := (T.prod_attach g).symm
      _ = ∏ j : Fin T.card, pauliBool (w j) (x (numbering T j)) (y (numbering T j)) := by
        refine Fintype.prod_equiv (numbering T).symm _ _ fun i => ?_
        simp [g, letters, i.property]
      _ = _ := rfl
  rw [ite_eq_right he]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  have h : x i.val ≠ y i.val := hi
  exact prod_eq_zero (mem_univ i.val) (by simp [letters, i.property, h])

end Qatlib.Papers.QImagTime19.MainResults.CutContraction
