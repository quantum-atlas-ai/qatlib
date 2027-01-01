/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.SpinBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact action on the complete product family

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}


namespace ProductState

/-- The energy label is the sum of the one-spin energy labels. -/
def label (s : ℝ) (b : Bits n) := n*base s+splitSize s*weight b

/-- A flip at one site changes just one factor. -/
theorem wave_flip (s : ℝ) (b x : Bits n) (i : Fin n) :
    wave s b (turn i x) = spin s (b i) (!x i) *
      ∏ j ∈ Finset.univ.erase i, spin s (b j) (x j) := by
  unfold wave
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp [turn]
  exact Finset.prod_congr rfl fun j hj => by simp [turn,(Finset.mem_erase.mp hj).1]

/-- One site's contribution to the full matrix action. -/
theorem site_eq (s : ℝ) (b x : Bits n) (i : Fin n) :
    ((1-s)/2+s*(x i).toNat)*wave s b x - (1-s)/2*wave s b (turn i x) =
      (base s+splitSize s*(b i).toNat)*wave s b x := by
  rw [wave_flip,wave,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [← mul_assoc,← sub_mul,spin_eq]

/-- The product states are actual eigenvectors of the unpermuted Hamiltonian. -/
theorem wave_eq (s : ℝ) (b : Bits n) :
    model (Equiv.refl (Bits n)) s *ᵥ wave s b = label s b • wave s b := by
  funext x
  rw [model,field_action,Pi.smul_apply,smul_eq_mul]
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => site_eq s b x i
  simp only [Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  simp only [label,cost,Equiv.refl_symm,Equiv.refl_apply,weight,Nat.cast_sum]
  rw [mul_comm ((1-s)/2) (n:ℝ)]
  exact e

end ProductState

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
