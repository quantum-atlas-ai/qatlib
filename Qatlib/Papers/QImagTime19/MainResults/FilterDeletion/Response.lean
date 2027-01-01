/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FilterDeletion.Capacity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform control of normalized responses under local filter deletion
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FilterDeletion

open Finset

variable {ι : Type} [DecidableEq ι] {P Q D E B : Finset ι}
  {i : ι} {a : ι → Finset ι} {d : ℕ} {b : ℝ}
variable {U : Finset ι} {w : ι → ℝ} {X : Finset ι → Finset ι → ℂ}

/-- Algebraic identities of an ordered, normalized filter expansion.
The first argument forces perturbations. The second argument specifies
the updates left in their physical, unexpanded form. -/
structure Laws (U : Finset ι) (a : ι → Finset ι) (w : ι → ℝ)
    (X : Finset ι → Finset ι → ℂ) : Prop where
  /-- The purely forced product has the pointwise norm bound. -/
  base : ∀ P, ‖X P ∅‖ ≤ ∏ j ∈ P, w j
  /-- A product input factors across untouched sites. -/
  separate : ∀ P D, D ⊆ U → Disjoint P D → active a P D = ∅ → X P D = X P ∅
  /-- Delete one filter from the numerator and the normalizing factor. -/
  update : ∀ P D i, D ⊆ U → Disjoint P D → i ∈ D →
    X P D * (1 + X {i} (D.erase i)) = X P (D.erase i) + X (insert i P) (D.erase i)

theorem denominator {z : ℂ} (hz : ‖z‖ ≤ 2*b) : 1-2*b ≤ ‖1+z‖ := by
  have h := norm_sub_norm_le (1:ℂ) (-z)
  rw [norm_one,norm_neg,sub_neg_eq_add] at h
  exact (sub_le_sub_left hz 1).trans h

theorem absorbs (hp : 0 ≤ b) (hs : b ≤ 1/32) :
    1+4*b+4*b*(1+16*b) ≤ (1+16*b)*(1-2*b) := by
  nlinarith only [hp,mul_le_mul_of_nonneg_left hs hp]

private theorem one_step {x y z u : ℂ} {c : ℝ} (hp : 0 ≤ b) (hs : b ≤ 1/32)
    (hc : 0 ≤ c) (he : x*(1+u) = y+z) (hu : ‖u‖ ≤ 2*b)
    (hy : ‖y‖ ≤ c) (hz : ‖z‖ ≤ 2*b*c) : ‖x‖ ≤ c*(1+16*b) := by
  have h : 1+2*b ≤ (1+16*b)*(1-2*b) := by
    nlinarith only [hp,sq_nonneg b,absorbs hp hs]
  apply le_of_mul_le_mul_right _ (by linarith only [hs] : 0 < 1-2*b)
  calc
    _ ≤ ‖x‖*‖1+u‖ := mul_le_mul_of_nonneg_left (denominator hu) (norm_nonneg _)
    _ = ‖y+z‖ := by rw [←norm_mul,he]
    _ ≤ c+2*b*c := (norm_add_le _ _).trans (add_le_add hy hz)
    _ = c*(1+2*b) := by ring
    _ ≤ _ := by rw [mul_assoc c]; exact mul_le_mul_of_nonneg_left h hc

/-- Uniform over all subsets D and all insertions P. The estimate
does not contain the size of the untouched region. -/
theorem response (hw : Weak U a w b) (hx : Laws U a w X)
    (hd : D ⊆ U) (hp : Disjoint P D) :
    ‖X P D‖ ≤ capacity a w b P D := by
  induction D using Finset.strongInductionOn generalizing P with
  | _ D ih =>
    by_cases ht : active a P D = ∅
    · rw [hx.separate P D hd hp ht,capacity,ht,card_empty,pow_zero,mul_one]
      exact hx.base P
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ht
    have hm := (mem_inter.mp hi).1
    have hu := hd hm
    have he := erase_ssubset hm
    have hd' := he.le.trans hd
    have hp' := Disjoint.mono_right he.le hp
    rw [capacity_restore w b hi]
    exact one_step hw.nonneg hw.small (hw.positive _ _) (hx.update P D i hd hp hm)
      ((ih _ he hd' (disjoint_singleton_left.mpr (notMem_erase _ _))).trans (hw.single hu _))
      (ih _ he hd' hp')
      ((ih _ he hd' (disjoint_insert_left.mpr ⟨notMem_erase _ _,hp'⟩)).trans
        (hw.force hu (fun h => disjoint_left.mp hp h hm) _))

end Qatlib.Papers.QImagTime19.MainResults.FilterDeletion
