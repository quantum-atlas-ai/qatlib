/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FilterDeletion.Step
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A finite exponential truncation estimate for ordered filters
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FilterDeletion

open Finset

variable {ι : Type} [DecidableEq ι] {P Q D E B : Finset ι}
  {i : ι} {a : ι → Finset ι} {d : ℕ} {b : ℝ}
variable {U : Finset ι} {w : ι → ℝ} {X : Finset ι → Finset ι → ℂ}

/-- Remove an arbitrary collection of updates beyond graph distance d
from the forced labels. The normalized response changes by at most
twice the local capacity times 2⁻ᵈ. No reordering of filters is assumed. -/
theorem delete (hw : Weak U a w b) (hx : Laws U a w X)
    (hd : D ⊆ U) (hp : Disjoint P D) (ha : Away a B d P) :
    2^d*‖X P D - X P (D \ B)‖ ≤ 2*capacity a w b P D := by
  induction D using Finset.strongInductionOn generalizing P d with
  | _ D ih =>
    have hs : D \ B ⊆ D := sdiff_subset
    have hd' := hs.trans hd
    have hp' := Disjoint.mono_right hs hp
    cases d with
    | zero =>
      rw [pow_zero,one_mul,two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (response hw hx hd hp)
        ((response hw hx hd' hp').trans (hw.mono P hs)))
    | succ d =>
      by_cases ht : active a P D = ∅
      · have ht' : active a P (D \ B) = ∅ :=
          Subset.antisymm ((active_mono hs).trans ht.le) (empty_subset _)
        rw [hx.separate P D hd hp ht,hx.separate P _ hd' hp' ht',sub_self,norm_zero,mul_zero]
        exact mul_nonneg (by norm_num) (hw.positive _ _)
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ht
      obtain ⟨hf,ha₁,ha₂⟩ := ha.next hi
      have hm := (mem_inter.mp hi).1
      have hu := hd hm
      have hh := erase_ssubset hm
      have hD := hh.le.trans hd
      have hP := Disjoint.mono_right hh.le hp
      have hZ : Disjoint {i} (D.erase i) := disjoint_singleton_left.mpr (notMem_erase _ _)
      have hI := disjoint_insert_left.mpr ⟨notMem_erase _ _,hP⟩
      have h₀ := hx.update P D i hd hp hm
      have h₁ := hx.update P _ i hd' hp' (mem_sdiff.mpr ⟨hm,hf⟩)
      rw [show (D \ B).erase i = D.erase i \ B by
        ext j; simp [and_assoc]] at h₁
      have h₂ := (response hw hx hd' hp').trans (hw.mono P hs)
      have h₃ := ih _ hh hD hP ha
      rw [capacity_restore w b hi] at h₂ ⊢
      rw [pow_succ] at h₃ ⊢
      exact transfer hw.nonneg hw.small (hw.positive _ _) (by positivity) h₀ h₁
        ((response hw hx hD hZ).trans (hw.single hu _)) h₂ h₃
        ((ih _ hh hD hI ha₁).trans (mul_le_mul_of_nonneg_left
          (hw.force hu (fun h => disjoint_left.mp hp h hm) _) (by norm_num)))
        ((ih _ hh hD hZ ha₂).trans (mul_le_mul_of_nonneg_left (hw.single hu _) (by norm_num)))

end Qatlib.Papers.QImagTime19.MainResults.FilterDeletion
