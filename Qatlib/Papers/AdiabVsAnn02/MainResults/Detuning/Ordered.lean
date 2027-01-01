/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.Embedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A two-sided spectral comparison with the full bit space
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning

open Real Coherent Tunneling Matrix Finset Triple ActionRate
variable {n i j k q : ℕ} {s t u v : ℝ}

open Annealing WeightSector
variable {x y : Bits n → ℝ} {z w : Bits n} {d E₀ μ g : ℝ}
open StrongField (clip basis_dot basis_injective)
variable {V₀ : ℕ → ℝ} {v : Fin (n+1) → ℝ}

/-- The ordered full-space gap varies continuously, even at the endpoints. -/
theorem all_continuous (q n : ℕ) : Continuous (allGapAt q n) := by
  apply continuous_gap (symmetric q n)
  intro i j
  simp only [matrix,full,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  fun_prop

private theorem upper_open (hn : 4 ≤ n) (hq : 3 ≤ q) (hs : s ∈ Set.Ico (0:ℝ) 1) :
    allGapAt q n s ≤ symGapAt q n s := by
  obtain ⟨v,w,hp,hg,he,hw,ho,ht⟩ := positive_pair hn hq hs.2
  obtain ⟨V₀,rfl⟩ := StrongField.extend_clip v
  have hm : Mode q n s V₀ := ⟨hn,hq,hs,fun i hi => hp ⟨i,by omega⟩,hg,he⟩
  have hh := pair_bound (symmetric q n s) (card_cube (by omega)) (ground_ref hm)
    ((basis_norm _).trans hg.1) ((basis_norm _).trans hw) ((basis_dot _ _).trans ho)
  rw [basis_mean,basis_mean] at hh
  unfold allGapAt
  linarith only [hh,ht]

private theorem lower_open (hn : 64 ≤ n) (hq : 3 ≤ q) (hs : s ∈ Set.Ico (0:ℝ) 1) :
    min (spacing q n) (symGapAt q n s) ≤ allGapAt q n s := by
  rcases le_or_gt (spacing q n) (allGapAt q n s) with hh|hh
  · exact (min_le_left _ _).trans hh
  obtain ⟨V₀,hm⟩ := mode_exists (by omega : 4 ≤ n) hq hs
  obtain ⟨x,y,hx,hy,ho,he,hf⟩ := ground_pair (symmetric q n s) (card_cube (by omega))
  have h₀ := ground_energy hm hx
  have h₁ : mean x (matrix q n s)-lowest q n s V₀ < spacing q n := by
    rw [h₀,sub_self]
    exact (spacing_bounds q (by omega : 0 < n)).1
  have h₂ : mean x (matrix q n s)+allGapAt q n s-lowest q n s V₀ < spacing q n := by
    rwa [h₀,add_sub_cancel_left]
  have hv := mean_of_eigen hf hy
  change mean y _ = mean x _ + allGapAt q n s at hv
  obtain ⟨v,rfl⟩ := low_embedding hn hm he h₁
  obtain ⟨w,rfl⟩ := low_embedding hn hm hf h₂
  have h₃ := pair_bound (symH_isHermitian q n s) (by rw [Fintype.card_fin]; omega)
    hm.ground ((basis_norm v).symm.trans hx.1) ((basis_norm w).symm.trans hy)
    ((basis_dot v w).symm.trans ho)
  rw [h₀,basis_mean] at hv
  rw [basis_mean,lowest] at h₀
  rw [lowest] at hv
  refine (min_le_right _ _).trans ?_
  change 2*mean _ _ + symGapAt q n s ≤ _ at h₃
  linarith only [h₀,hv,h₃]

/-- The full and sector gaps are bracketed uniformly on the entire closed
path, with any discrepancy confined to gaps above an inverse polynomial. -/
theorem ordered (hn : 64 ≤ n) (hq : 3 ≤ q) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    min (spacing q n) (symGapAt q n s) ≤ allGapAt q n s ∧
      allGapAt q n s ≤ symGapAt q n s := by
  have hh : Set.Ico (0:ℝ) 1 ⊆ {t | min (spacing q n) (symGapAt q n t) ≤ allGapAt q n t} ∩
      {t | allGapAt q n t ≤ symGapAt q n t} :=
    fun _ ht => ⟨lower_open hn hq ht,upper_open (by omega) hq ht⟩
  have h₁ := all_continuous q n
  have h₂ := symmetric_continuous q n
  have he := closure_minimal hh ((isClosed_le (continuous_const.min h₂) h₁).inter (isClosed_le h₁ h₂))
  rw [closure_Ico zero_ne_one] at he
  exact he hs

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
