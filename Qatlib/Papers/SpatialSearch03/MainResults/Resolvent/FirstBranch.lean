/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Interlacing
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.WeakMark
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The two branches meeting the zero Fourier pole at all positive couplings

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


variable {γ x : ℝ} {w i : V n d}

/-- A secular solution below the first nonzero unmarked pole, in units
of the coupling. Both signs are allowed. -/
def InnerRoot (γ : ℝ) (n d : ℕ) [NeZero n] (x : ℝ) : Prop :=
  x ≠ 0 ∧ (∀ m ∈ rest n d, x < energy m) ∧ secular γ n d (γ*x) = 1

/-- A branch in these units always determines a physical eigenvalue. -/
theorem InnerRoot.avoids (a : InnerRoot γ n d x) (hg : 0 < γ) (m : V n d) :
    γ * energy m ≠ γ*x := by
  apply (mul_right_injective₀ hg.ne').ne
  by_cases hm : m = 0
  · rw [hm,energy_zero]
    exact a.1.symm
  · exact (a.2.1 m (mem_erase.mpr ⟨hm,mem_univ _⟩)).ne'

/-- The root on the negative side is the unique ground level, even
when the unperturbed spectrum has degeneracies. -/
theorem ground_branch (hg : 0 < γ) (w : V n d) :
    ∃ x i, x < 0 ∧ InnerRoot γ n d x ∧ level γ w i = γ*x ∧
      ∀ l, l ≠ i → 0 < level γ w l := by
  obtain ⟨δ,hd,hf⟩ := ground_exists γ n d hg
  let x := -δ/γ
  have hx : x < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hd) hg
  have he : γ*x = -δ := mul_div_cancel₀ _ hg.ne'
  have hu : InnerRoot γ n d x :=
    ⟨hx.ne,fun _ h => hx.trans (rest_pos h),by rw [he];exact hf⟩
  obtain ⟨i,hi⟩ := root_level γ w (hu.avoids hg) hu.2.2
  refine ⟨x,i,hx,hu,hi,?_⟩
  intro l hl
  by_contra! h
  have hj := negative_level γ w hg hd hf l (lt_of_le_of_ne h (level_ne_zero hg w l))
  exact hl (simple_level γ w (i:=i) (by rw [hi];exact hu.avoids hg)
    (hj.trans (hi.trans he).symm)).symm

/-- The root immediately to the right of zero is the first excited
level. Orthogonality at a degenerate unperturbed energy creates no
extra states below it. -/
theorem excited_branch (hn : 1 < n) (hd : 0 < d) (hg : 0 < γ) (w : V n d) :
    ∃ x i, 0 < x ∧ InnerRoot γ n d x ∧ level γ w i = γ*x ∧
      ∀ l, 0 < level γ w l → γ*x ≤ level γ w l := by
  obtain ⟨b,hb,hmin⟩ := bottom_interval hn hd hg
  obtain ⟨E,⟨hE,hf⟩,_⟩ := hb.unique
  let x := E / γ
  have he : γ*x = E := mul_div_cancel₀ _ hg.ne'
  have hx : 0 < x := div_pos hE.1 hg
  have hp : ∀ m ∈ rest n d, E < γ * energy m :=
    fun m hm => hE.2.trans_le (hmin m hm)
  have hu : InnerRoot γ n d x := by
    refine ⟨hx.ne',?_,by rw [he];exact hf⟩
    intro m hm
    exact (div_lt_iff₀' hg).mpr (hp m hm)
  obtain ⟨i,hi⟩ := root_level γ w (hu.avoids hg) hu.2.2
  exact ⟨x,i,hx,hu,hi,by rw [he];exact first_positive w hp hf⟩

/-- The dimensionless signed displacement times the signed detuning
is bounded by one. This single inequality controls either aligned branch. -/
theorem InnerRoot.detuning (a : InnerRoot γ n d x) (hg : 0 < γ) :
    x * ((n:ℝ)^d * (latSum1 n d - γ)) ≤ 1 := by
  have he := secular_crossing hg a.1 a.2.2
  rw [crossing_expand γ a.2.1] at he
  have hh : 0 ≤ remainder n d x :=
    sum_nonneg fun _ hm => inv_nonneg.mpr
      (mul_nonneg (rest_pos hm).le (sub_nonneg.mpr (a.2.1 _ hm).le))
  linarith [mul_nonneg (sq_nonneg x) hh]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
