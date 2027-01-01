/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PoleInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Strict interlacing of the visible states between distinct walk poles

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


variable {γ a b x y : ℝ}

/-- The reciprocal sum is strictly increasing on each component of
the complement of the distinct unperturbed energy values. -/
theorem Neighbors.strict (h : Neighbors γ n d a b) :
    StrictMonoOn (secular γ n d) (Set.Ioo a b) := by
  intro x hx y hy he
  apply mul_lt_mul_of_pos_left _ (inv_pos.mpr (volume_pos n d))
  apply sum_lt_sum_of_nonempty univ_nonempty
  intro m _
  change (γ * energy m - x)⁻¹ < (γ * energy m - y)⁻¹
  rcases h.2.2.2 m with hl|hl
  · rw [← neg_sub x,← neg_sub y,inv_neg,inv_neg,neg_lt_neg_iff]
    exact inv_strictAnti₀ (sub_pos.mpr (hl.trans_lt hx.1)) (sub_lt_sub_right he _)
  · exact inv_strictAnti₀ (sub_pos.mpr (hy.2.trans_le hl)) (sub_lt_sub_left he _)

/-- There is precisely one secular solution in each open interval
between consecutive distinct unperturbed energies. -/
theorem Neighbors.unique (h : Neighbors γ n d a b) :
    ∃! E : ℝ, E ∈ Set.Ioo a b ∧ secular γ n d E = 1 := by
  obtain ⟨hl,hr⟩ := cleared_signs h
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc h.1.le (cleared_continuous h)
    (show 0 ∈ Set.Icc (cleared γ n d a b a) (cleared γ n d a b b) from ⟨hl.le,hr.le⟩)
  have hi : x ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne hx.1 (by rintro rfl;linarith),lt_of_le_of_ne hx.2 (by rintro rfl;linarith)⟩
  have hv := (cleared_iff hi).mp he
  exact ⟨x,⟨hi,hv⟩,fun y hy => h.strict.injOn hy.1 hi (hy.2.trans hv.symm)⟩

/-- The secular solution is a simple eigenvalue of the actual search
Hamiltonian for each choice of the marked vertex. -/
theorem Neighbors.spectral (h : Neighbors γ n d a b) (w : V n d) :
    ∃! i, level γ w i ∈ Set.Ioo a b := by
  obtain ⟨E,⟨hE,hf⟩,hu⟩ := h.unique
  obtain ⟨i,hi⟩ := root_level γ w (h.no_poles hE) hf
  refine ⟨i,by change level γ w i ∈ Set.Ioo a b; rwa [hi],?_⟩
  intro j hj
  have he := hu _ ⟨hj,level_root γ w j (h.no_poles hj)⟩
  exact simple_level γ w (h.no_poles hj) (hi.trans he.symm)

/-- The nonzero momentum set is inhabited on a nontrivial periodic lattice. -/
theorem rest_nonempty (hn : 1 < n) (hd : 0 < d) : (rest n d).Nonempty := by
  by_contra h
  have he := width_sq n d
  rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at he
  exact (sq_pos_of_pos (width_pos hn hd)).ne' he

/-- A first interval exists for every strictly positive coupling. -/
theorem bottom_interval (hn : 1 < n) (hd : 0 < d) (hg : 0 < γ) :
    ∃ b, Neighbors γ n d 0 b ∧ ∀ m ∈ rest n d, b ≤ γ * energy m := by
  obtain ⟨m,hm,h⟩ := exists_min_image (rest n d) (fun m => γ * energy m) (rest_nonempty hn hd)
  refine ⟨γ * energy m,⟨mul_pos hg (rest_pos hm),⟨0,by simp⟩,⟨m,rfl⟩,?_⟩,h⟩
  intro u
  by_cases hu : u = 0
  · left
    simp [hu]
  exact Or.inr (h u (mem_erase.mpr ⟨hu,mem_univ _⟩))

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
