/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.FineMass
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Between
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The ground and first excited levels across all marked sites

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


variable {γ x y ε : ℝ} {w i j : V n d}

/-- The two positive displacements describing the central spectral pair.
The first coordinate is the absolute value on the negative side. -/
def Central (n d : ℕ) [NeZero n] (γ x y : ℝ) : Prop :=
  InBand n d 1 x ∧ InBand n d 1 y ∧
    secular γ n d (-(γ*x)) = 1 ∧ secular γ n d (γ*y) = 1

/-- The same central pair works for every marked vertex. -/
theorem Fine.central (a : Fine n d γ ε) : ∃ x y, Central n d γ x y := by
  obtain ⟨y,x,hy,hx,hf,hg⟩ := a.tuned.roots
  exact ⟨x,y,hx,hy,hg,hf⟩

/-- There is one simple level on each side of zero, and the rest of the
spectrum lies strictly above the positive member of the pair. -/
theorem Fine.ordered (a : Fine n d γ ε) (b : Central n d γ x y) (w : V n d) :
    ∃ i j, i ≠ j ∧ level γ w i = -(γ*x) ∧ level γ w j = γ*y ∧
      ∀ l, l ≠ i → l ≠ j → γ*y < level γ w l := by
  obtain ⟨hx,hy,hf,hg⟩ := b
  have hm := mul_pos a.rate hx.pos
  have hp := mul_pos a.rate hy.pos
  have h : ∀ m ∈ rest n d, γ*y < γ * energy m := fun m hm =>
    mul_lt_mul_of_pos_left
      (a.tuned.inside (x:=y) (by rw [abs_of_pos hy.pos];exact hy.upper) m hm) a.rate
  have hv : ∀ m : V n d, γ * energy m ≠ -(γ*x) := fun m =>
    ((neg_neg_of_pos hm).trans_le (mul_nonneg a.rate.le (energy_nonneg m))).ne'
  have hu := a.tuned.avoids hy
  obtain ⟨i,hi⟩ := root_level γ w hv hf
  obtain ⟨j,hj⟩ := root_level γ w hu hg
  refine ⟨i,j,fun hij => ?_,hi,hj,?_⟩
  · rw [hij,hj] at hi
    linarith
  intro l hli hlj
  rcases lt_or_gt_of_ne (level_ne_zero a.rate w l) with hl|hl
  · have he := (negative_level γ w a.rate hm hf l hl).trans hi.symm
    exact (hli (simple_level γ w (i:=i) (by rwa [hi]) he).symm).elim
  · apply lt_of_le_of_ne (first_positive w h hg l hl)
    intro he
    exact hlj (simple_level γ w (i:=j) (by rwa [hj]) (he.symm.trans hj.symm)).symm

/-- Both central levels and the gap are close to their leading terms
without any assumptions on the multiplicity of nonzero unmarked energies. -/
theorem Fine.energy_errors (a : Fine n d γ ε) (b : Central n d γ x y) :
    |x * width n d - 1| ≤ 36*ε ∧ |y * width n d - 1| ≤ 36*ε ∧
      |(γ*y - -(γ*x)) * width n d - 2*γ| ≤ 72*γ*ε := by
  obtain ⟨hx,hy,hf,hg⟩ := b
  have hm := a.root_error (x := -x)
    (by rw [abs_neg,abs_of_pos hx.pos];linarith [hx.upper])
    (neg_ne_zero.mpr hx.pos.ne') (by rw [mul_neg];exact hf)
  have hp := a.root_error (x := y)
    (by rw [abs_of_pos hy.pos];linarith [hy.upper])
    hy.pos.ne' hg
  rw [abs_neg,abs_of_pos hx.pos] at hm
  rw [abs_of_pos hy.pos] at hp
  refine ⟨hm,hp,?_⟩
  rw [show (γ*y - -(γ*x))*width n d - 2*γ =
    γ*((x*width n d-1)+(y*width n d-1)) by ring,abs_mul,abs_of_pos a.rate]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hm hp)) a.rate.le).trans_eq
    (by ring)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
