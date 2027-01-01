/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.TransitionRate
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Expanded
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transposition symmetry of the weight representation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning

open Real Coherent Tunneling Matrix Finset Triple ActionRate
variable {n i j k q : ℕ} {s t u v : ℝ}

open Annealing WeightSector
variable {x y : Bits n → ℝ} {z w : Bits n} {d E₀ μ g : ℝ}

private theorem count_ones (z : Bits n) :
    Fintype.card {i // z i = true} = hammingWeight z := by
  rw [Fintype.card_subtype]
  simp [hammingWeight,bitToNat,Finset.sum_boole]

/-- Equal-weight strings are related by a permutation of all bit positions. -/
theorem permutation (h : hammingWeight z = hammingWeight w) :
    ∃ e : Equiv.Perm (Fin n), z ∘ e = w := by
  let P := fun i => w i = true
  let Q := fun i => z i = true
  have he : Fintype.card (Subtype P) = Fintype.card (Subtype Q) :=
    (count_ones w).trans (h.symm.trans (count_ones z).symm)
  have hf : Fintype.card {i // ¬P i} = Fintype.card {i // ¬Q i} := by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,he]
  let a := Fintype.equivOfCardEq he
  let b := Fintype.equivOfCardEq hf
  let e := (Equiv.sumCompl P).symm.trans ((Equiv.sumCongr a b).trans (Equiv.sumCompl Q))
  refine ⟨e,?_⟩
  funext i
  by_cases hi : P i
  · have hj : z (a ⟨i,hi⟩) = true := (a ⟨i,hi⟩).property
    simp only [e,Function.comp_apply,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_pos hi,
      Equiv.sumCongr_apply,Sum.map_inl,Equiv.sumCompl_apply_inl]
    exact hj.trans (show w i = true from hi).symm
  have hj : z (b ⟨i,hi⟩) ≠ true := (b ⟨i,hi⟩).property
  simp only [e,Function.comp_apply,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_neg hi,
    Equiv.sumCongr_apply,Sum.map_inr,Equiv.sumCompl_apply_inr]
  exact (Bool.eq_false_iff.mpr hj).trans (Bool.eq_false_iff.mpr hi).symm

/-- Invariance under all transpositions implies constancy on each weight layer. -/
theorem radial (hx : ∀ i j : Fin n, ∀ z, x (z ∘ Equiv.swap i j) = x z)
    (h : hammingWeight z = hammingWeight w) : x z = x w := by
  obtain ⟨e,rfl⟩ := permutation h
  clear h
  have he : ∀ y : Bits n, x (y ∘ e) = x y := by
    induction e using Equiv.Perm.swap_induction_on with
    | one => exact fun _ => rfl
    | swap_mul f i j _ ih =>
      intro y
      exact (ih (y ∘ Equiv.swap i j)).trans (hx i j y)
  exact (he z).symm

/-- Every transposition-invariant vector belongs to the range of the
normalized weight embedding. -/
theorem in_range (hx : ∀ i j : Fin n, ∀ z, x (z ∘ Equiv.swap i j) = x z) :
    ∃ v : Fin (n+1) → ℝ, basis n *ᵥ v = x := by
  classical
  let f := fun i : Fin (n+1) =>
    if h : ∃ z, index z = i then x (Classical.choose h) else 0
  refine ⟨fun i => √(Nat.choose n i.val:ℝ)*f i,?_⟩
  funext z
  have he : ∃ w, index w = index z := ⟨z,rfl⟩
  have hv : f (index z) = x z := by
    rw [show f (index z) = x (Classical.choose he) by unfold f; rw [dite_eq_left he]]
    exact radial hx (congrArg Fin.val (Classical.choose_spec he))
  have hp := Nat.choose_pos (Annealing.weight_le z)
  rw [expand,hv]
  exact inv_mul_cancel_left₀ (by positivity : √(Nat.choose n (hammingWeight z):ℝ) ≠ 0) _

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
