/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.OrderedFilters.Ratio

@[expose] public section

/-!
# From exact ordered products to the deletion identities
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.OrderedFilters

open Finset
open Qatlib.Papers.QImagTime19.MainResults.FilterDeletion

variable {ι M : Type} [DecidableEq ι] [NormedRing M]
  {V : ι → M → M} {γ : List ι} {P D U : Finset ι}
  {a : ι → Finset ι} {w : ι → ℝ} {i : ι} {φ : M → ℂ}

/-- A contractive normalized test of an ordered expansion satisfies
the deletion laws if separated factors decouple and the unmarked
products have nonzero normalizing factors. -/
theorem laws [NormOneClass M] (hg : γ.Nodup) (hall : ∀ i, i ∈ γ)
    (ha : ∀ j x y, V j (x+y) = V j x + V j y)
    (hv : ∀ i x, ‖V i x‖ ≤ w i * ‖x‖) (hn : ∀ i, 0 ≤ w i)
    (hφ : ∀ x y, φ (x+y) = φ x + φ y) (hc : ∀ x, ‖φ x‖ ≤ ‖x‖) (hu : φ 1 = 1)
    (hz : ∀ D ⊆ U, φ (run V ∅ D γ) ≠ 0)
    (hs : ∀ P D, D ⊆ U → Disjoint P D → active a P D = ∅ →
      φ (run V P D γ) = φ (run V P ∅ γ)*φ (run V ∅ D γ)) :
    Laws U a w (ratio V φ γ) := by
  constructor
  · intro P
    have hp : P ⊆ γ.toFinset := fun j _ => List.mem_toFinset.mpr (hall j)
    have h := norm_run hn hv hg P
    rw [inter_eq_right.mpr hp] at h
    rw [ratio,empty,hu,div_one]
    exact (hc _).trans h
  · intro P D hd hp he
    rw [ratio,ratio,hs P D hd hp he,empty,hu,div_one,mul_div_cancel_right₀ _ (hz D hd)]
  · intro P D i hd hp hi
    exact update ha hφ hg (hall _) (fun h => disjoint_left.mp hp h hi) hi
      (hz D hd) (hz _ ((erase_subset _ _).trans hd))

end Qatlib.Papers.QImagTime19.MainResults.OrderedFilters
