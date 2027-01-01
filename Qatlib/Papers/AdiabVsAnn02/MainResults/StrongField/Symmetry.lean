/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Tensor
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Product changes preserve the actual Hamming-weight subspace
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Annealing WeightSector Finset Matrix Real

variable {n : ℕ} {d s : ℝ}

private theorem weight_card (z : Bits n) :
    Fintype.card {i : Fin n // z i = true} = hammingWeight z := by
  rw [Fintype.card_subtype,card_filter]
  rfl

/-- Equal-weight strings differ by a coordinate permutation. -/
theorem relabel {z y : Bits n} (h : hammingWeight z = hammingWeight y) :
    ∃ σ : Equiv.Perm (Fin n), z = y ∘ σ := by
  let e : {i // z i = true} ≃ {i // y i = true} :=
    Fintype.equivOfCardEq ((weight_card z).trans (h.trans (weight_card y).symm))
  refine ⟨e.extendSubtype,?_⟩
  funext i
  change z i = y (e.extendSubtype i)
  by_cases hi : z i = true
  · exact hi.trans (e.extendSubtype_mem i hi).symm
  · have hj := e.extendSubtype_not_mem i hi
    exact (Bool.eq_false_iff.mpr hi).trans (Bool.eq_false_iff.mpr hj).symm

private def permBits (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Bits n) where
  toFun z := z ∘ σ
  invFun z := z ∘ σ.symm
  left_inv z := by ext; simp
  right_inv z := by ext; simp

/-- A rotated symmetric vector has the same value at every string
of a given weight. -/
theorem symmetric (p : ℝ) (v : Fin (n+1) → ℝ) {z y : Bits n}
    (h : hammingWeight z = hammingWeight y) :
    (cube p n *ᵥ (basis n *ᵥ v)) z = (cube p n *ᵥ (basis n *ᵥ v)) y := by
  obtain ⟨σ,rfl⟩ := relabel h
  change (∑ t, cube p n (y ∘ σ) t * (basis n *ᵥ v) t) =
    ∑ t, cube p n y t * (basis n *ᵥ v) t
  rw [← Equiv.sum_comp (permBits σ)]
  refine sum_congr rfl fun t _ => ?_
  change cube p n (y ∘ σ) (t ∘ σ) * (basis n *ᵥ v) (t ∘ σ) = _
  rw [cube_perm,expand,expand]
  have he : hammingWeight (t ∘ σ) = hammingWeight t :=
    Equiv.sum_comp σ (fun i => bitToNat (t i))
  have hi : index (t ∘ σ) = index t := Fin.ext he
  rw [he,hi]

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
