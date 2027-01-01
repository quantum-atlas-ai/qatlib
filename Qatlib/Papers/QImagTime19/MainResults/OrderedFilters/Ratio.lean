/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.OrderedFilters.Expansion
public import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Normalized responses of an ordered expansion
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.OrderedFilters

open Finset
open Qatlib.Papers.QImagTime19.MainResults.FilterDeletion

variable {ι M : Type} [DecidableEq ι] [NormedRing M]
  {V : ι → M → M} {γ : List ι} {P D U : Finset ι}
  {a : ι → Finset ι} {w : ι → ℝ} {i : ι} {φ : M → ℂ}

/-- Divide the expectation of the marked product by that of the
corresponding physical word without any forced perturbation. -/
def ratio (V : ι → M → M) (φ : M → ℂ) (γ : List ι) (P D : Finset ι) :=
  φ (run V P D γ) / φ (run V ∅ D γ)

theorem norm_run [NormOneClass M] (hn : ∀ i, 0 ≤ w i)
    (hv : ∀ i x, ‖V i x‖ ≤ w i * ‖x‖)
    (hg : γ.Nodup) (P : Finset ι) :
    ‖run V P ∅ γ‖ ≤ ∏ i ∈ γ.toFinset ∩ P, w i := by
  induction γ with
  | nil => simp [run]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hg
    rw [List.toFinset_cons]
    by_cases h : i ∈ P
    · have hh : i ∉ l.toFinset ∩ P := by simp [hi]
      rw [insert_inter_of_mem h,prod_insert hh]
      simp only [run,h,ite_true]
      exact (hv i _).trans (mul_le_mul_of_nonneg_left (ih hl) (hn i))
    · rw [insert_inter_of_notMem h]
      simpa only [run,h,ite_false,notMem_empty] using ih hl

private theorem algebra {x y z a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : x = y+z) (hc : a = b+c) :
    (x/a)*(1+c/b) = y/b+z/b := by
  rw [show (1:ℂ)+c/b = a/b from by rw [hc,add_div,div_self hb],
    ←add_div,←hx]
  field_simp

theorem update (hV : ∀ j x y, V j (x+y) = V j x + V j y)
    (hφ : ∀ x y, φ (x+y) = φ x + φ y)
    (hg : γ.Nodup) (hi : i ∈ γ) (hp : i ∉ P) (hd : i ∈ D)
    (h₀ : φ (run V ∅ D γ) ≠ 0) (h₁ : φ (run V ∅ (D.erase i) γ) ≠ 0) :
    ratio V φ γ P D * (1+ratio V φ γ {i} (D.erase i)) =
      ratio V φ γ P (D.erase i) + ratio V φ γ (insert i P) (D.erase i) := by
  apply algebra h₀ h₁
  · rw [expand hV hg hi hp hd,hφ]
  · rw [expand hV hg hi (notMem_empty _) hd,hφ]
    rfl

end Qatlib.Papers.QImagTime19.MainResults.OrderedFilters
