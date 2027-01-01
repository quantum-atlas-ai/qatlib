/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Cost
import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-!
# Weight sectors of the n-bit register

The weight classes are exactly the orbits under coordinate permutations.
Normalized replication of each coefficient on its orbit realizes the
n+1 dimensional space of symmetric states in the full register.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming

open Qatlib.Papers.AdiabVsAnn02.MainResults (hammingWeight bitToNat)

variable {n : ℕ}

/-- Index of a string in the register of weights from zero through n. -/
def index (x : Fin n → Bool) : Fin (n+1) := ⟨hammingWeight x,Nat.lt_succ_of_le (weight_le x)⟩

private theorem support_card (x : Fin n → Bool) :
    (Finset.univ.filter fun i => x i = true).card = hammingWeight x := by
  simp only [Finset.card_filter,hammingWeight,bitToNat]

/-- Every weight class contains a bit string. -/
theorem index_surjective : Function.Surjective (index (n := n)) := by
  intro w
  have hw : w.val ≤ (Finset.univ : Finset (Fin n)).card := by
    simpa using Nat.le_of_lt_succ w.isLt
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq hw
  refine ⟨fun i => decide (i ∈ s),Fin.ext ?_⟩
  change hammingWeight _ = w.val
  rw [← support_card]
  simpa using hs

/-- A coordinate permutation relating two strings of equal weight. -/
theorem perm_of_index {x y : Fin n → Bool} (h : index x = index y) :
    ∃ σ : Equiv.Perm (Fin n), x ∘ σ.symm = y := by
  have hc : (Finset.univ.filter fun i => x i = true).card =
      (Finset.univ.filter fun i => y i = true).card := by
    rw [support_card,support_card]
    exact congrArg Fin.val h
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_map_finset_eq _ _ hc
  refine ⟨σ,?_⟩
  funext i
  apply Bool.eq_iff_iff.mpr
  have he := congrArg (fun s => i ∈ s) hσ
  simpa only [Finset.mem_map_equiv,Finset.mem_filter,Finset.mem_univ,true_and,
    Function.comp_apply] using Iff.of_eq he

/-- The orbit of strings at one fixed weight. -/
def sector (w : Fin (n+1)) := Finset.univ.filter fun x : Fin n → Bool => index x = w

/-- Each sector has positive cardinality. -/
theorem sector_pos (w : Fin (n+1)) : 0 < (sector w).card := by
  obtain ⟨x,h⟩ := index_surjective w
  exact Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

/-- Normalization factor of a sum over a weight class. -/
def factor (w : Fin (n+1)) := Real.sqrt (sector w).card

/-- No sector has a vanishing normalization factor. -/
theorem factor_ne (w : Fin (n+1)) : (factor w : ℂ) ≠ 0 := by
  have h : 0 < ((sector w).card : ℝ) := by exact_mod_cast sector_pos w
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h).ne'

/-- Linear embedding from amplitudes indexed by weights to the full register. -/
def expand (n : ℕ) : (Fin (n+1) → ℂ) →ₗ[ℂ] ((Fin n → Bool) → ℂ) where
  toFun f x := f (index x) / factor (index x)
  map_add' f g := by funext x; exact add_div _ _ _
  map_smul' r f := by funext x; exact mul_div_assoc _ _ _

/-- The embedding preserves all n+1 coefficients. -/
theorem expand_injective (n : ℕ) : Function.Injective (expand n) := by
  intro f g h
  funext w
  obtain ⟨x,rfl⟩ := index_surjective w
  exact (div_left_inj' (factor_ne (index x))).mp (congrFun h x)

/-- The subspace of states that are constant on each weight sector. -/
def symmetric (n : ℕ) := LinearMap.range (expand n)

/-- The dimension of the symmetric subspace. -/
theorem dimension (n : ℕ) : Module.finrank ℂ (symmetric n) = n+1 := by
  rw [symmetric,LinearMap.finrank_range_of_inj (expand_injective n),
    Module.finrank_pi,Fintype.card_fin]

/-- Characterization without choices of orbit representatives. -/
theorem mem_symmetric {ψ : (Fin n → Bool) → ℂ} :
    ψ ∈ symmetric n ↔ ∀ x y, index x = index y → ψ x = ψ y := by
  constructor
  · rintro ⟨f,rfl⟩ x y h
    change f (index x) / factor (index x) = f (index y) / factor (index y)
    rw [h]
  · intro h
    choose a ha using (index_surjective (n := n))
    refine ⟨fun w => ψ (a w) * factor w,?_⟩
    funext x
    change ψ (a (index x)) * factor (index x) / factor (index x) = ψ x
    rw [mul_div_cancel_right₀ _ (factor_ne _),h _ _ (ha _)]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming
