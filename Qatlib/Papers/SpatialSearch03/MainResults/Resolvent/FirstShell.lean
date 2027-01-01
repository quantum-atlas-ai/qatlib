/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.IntegerModes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Separating the axial modes in the first integer shell

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}


/-- The summand of (39) at j = 2. The zero term is defined to vanish. -/
def inverseFourth (m : Frequency d) : ℝ := (frequencySq m)⁻¹ ^ 2

theorem inverseFourth_nonneg (m : Frequency d) : 0 ≤ inverseFourth m := sq_nonneg _

theorem inverseFourth_zero (d : ℕ) : inverseFourth (0 : Frequency d) = 0 := by
  simp [inverseFourth,frequencySq_zero]

/-- The at most 2d nearest integer points. -/
def axialModes (d : ℕ) : Finset (Frequency d) :=
  (univ.image fun i : Fin d => (Pi.single i (1:ℤ) : Frequency d)) ∪
  (univ.image fun i : Fin d => (Pi.single i (-1:ℤ) : Frequency d))

theorem axialModes_card (d : ℕ) : #(axialModes d) ≤ 2*d := by
  unfold axialModes
  refine (card_union_le _ _).trans ((add_le_add card_image_le card_image_le).trans ?_)
  simp [two_mul]

theorem int_square_one {a : ℤ} (ha : a ≠ 0) : 1 ≤ (a : ℝ)^2 := by
  have hb : (1 : ℝ) ≤ |(a : ℝ)| := by
    have : (1 : ℤ) ≤ |a| := by rw [abs_eq_max_neg]; omega
    exact_mod_cast this
  simpa using pow_le_pow_left₀ zero_le_one hb 2

theorem two_coordinates {m : Frequency d} {i j : Fin d}
    (hi : m i ≠ 0) (hj : m j ≠ 0) (hij : i ≠ j) : 2 ≤ frequencySq m := by
  have hu := sum_le_sum_of_subset_of_nonneg
    (f:=fun k => (m k : ℝ)^2) (subset_univ ({i,j} : Finset (Fin d)))
    (fun _ _ _ => sq_nonneg _)
  rw [sum_insert (by simpa using hij),sum_singleton] at hu
  unfold frequencySq
  linarith [int_square_one hi,int_square_one hj]

theorem off_axis {m : Frequency d} (hm : m ∈ integerShell d 0)
    (hu : m ∉ axialModes d) : 2 ≤ frequencySq m := by
  have hm' := (mem_sdiff.mp hm).2
  rw [integerCube_zero,mem_singleton] at hm'
  have hm1 := integerCube_mem.mp (mem_sdiff.mp hm).1
  obtain ⟨i,hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! h
    exact hm' (funext h)
  by_contra! h
  have he : m = Pi.single i (m i) := by
    funext j
    rw [Pi.single_apply]
    split
    · next hj => rw [hj]
    · next hj =>
      by_contra hh
      exact h.not_ge (two_coordinates hi hh (Ne.symm hj))
  have hv : m i = 1 ∨ m i = -1 := by have := hm1 i; omega
  apply hu
  rw [axialModes,mem_union]
  rcases hv with h|h
  · rw [h] at he
    exact .inl (mem_image.mpr ⟨i,mem_univ _,he.symm⟩)
  · rw [h] at he
    exact .inr (mem_image.mpr ⟨i,mem_univ _,he.symm⟩)

/-- Bounding the whole first shell by its maximum would lose enough precision
to mask the discrepancies in (40). Keep the axial points separate. -/
theorem first_shell_bound (d : ℕ) :
    ∑ m ∈ integerShell d 0, inverseFourth m ≤ ((3:ℝ)^d - 1 + 6*d) / 4 := by
  let s := integerShell d 0
  let a := s ∩ axialModes d
  have ha : a ⊆ s := inter_subset_left
  have hc : (#a : ℝ) ≤ 2 * (d:ℝ) := by
    exact_mod_cast (card_le_card (show a ⊆ axialModes d from inter_subset_right)).trans
      (axialModes_card d)
  have hs : (#s : ℝ) = 3^d - 1 := by
    have h := integerShell_card d 0
    norm_num at h
    exact h
  have hp : ∑ m ∈ a, inverseFourth m ≤ (#a : ℝ) := by
    have h : ∑ m ∈ a, inverseFourth m ≤ ∑ _m ∈ a, (1:ℝ) := by
      refine sum_le_sum fun m hm => ?_
      have hm' := (mem_sdiff.mp (ha hm)).2
      rw [integerCube_zero,mem_singleton] at hm'
      have hl := frequencySq_one hm'
      exact pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hl)) (inv_le_one_of_one_le₀ hl)
    simpa using h
  have hq : ∑ m ∈ s \ a, inverseFourth m ≤ (#s - (#a : ℝ)) / 4 := by
    have h : ∑ m ∈ s \ a, inverseFourth m ≤ ∑ _m ∈ s \ a, (1:ℝ)/4 := by
      refine sum_le_sum fun m hm => ?_
      obtain ⟨hx,hy⟩ := mem_sdiff.mp hm
      have hl := off_axis hx (fun he => hy (mem_inter.mpr ⟨hx,he⟩))
      have hw := pow_le_pow_left₀ (inv_nonneg.mpr (by linarith : 0 ≤ frequencySq m))
        (inv_anti₀ (by norm_num : (0:ℝ)<2) hl) 2
      norm_num [one_div] at hw
      simpa [inverseFourth] using hw
    rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset ha,Nat.cast_sub (card_le_card ha)] at h
    linarith
  rw [← sum_sdiff (f:=inverseFourth) ha]
  linarith

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
