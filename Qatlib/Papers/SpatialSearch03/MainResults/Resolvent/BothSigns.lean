/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Simultaneous negative and positive secular roots in the tuned band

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


variable {γ B L T x : ℝ}

/-- Absolute displacement from the zero pole in units of the unperturbed walk. -/
structure InBand (n d : ℕ) [NeZero n] (B x : ℝ) : Prop where
  pos : 0 < x
  lower : 1 ≤ (5*B+4) * (x * width n d)
  upper : x * width n d ≤ 2 * (B+1)

theorem Tuned.side (a : Tuned n d γ B) {q : ℝ} (hq : |q| = 1) :
    ∃ x, InBand n d B x ∧ secular γ n d (γ * (q * x)) = 1 := by
  let R := 2 * (B+1) / width n d
  have hw := a.scale
  have hb := a.window
  have hp : 0 < R := by unfold R; positivity
  have he : R * width n d = 2 * (B+1) := div_mul_cancel₀ _ hw.ne'
  have hi : ∀ z ∈ Set.Icc (0:ℝ) R, |q*z| * width n d ≤ 2 * (B+1) := by
    intro z hz
    rw [abs_mul,hq,one_mul,abs_of_nonneg hz.1,← he]
    exact mul_le_mul_of_nonneg_right hz.2 hw.le
  have hc : ContinuousOn (fun z => crossing n d γ (q*z)) (Set.Icc 0 R) := by
    refine (crossing_continuous (n := n) (d := d)
      (S := {y | |y| * width n d ≤ 2 * (B+1)}) γ
      (fun _ hy => a.inside hy)).comp (continuousOn_const.mul continuousOn_id) hi
  have hend : 1 ≤ crossing n d γ (q*R) := a.endpoint (by
    rw [abs_mul,hq,one_mul,abs_of_pos hp,he])
  obtain ⟨x,hx,hf⟩ := intermediate_value_Icc hp.le hc
    (show (1:ℝ) ∈ Set.Icc (crossing n d γ (q*0)) (crossing n d γ (q*R)) from
      ⟨by simp,hend⟩)
  have hl := a.root_size (hi x hx) hf
  have hu := hi x hx
  rw [abs_mul,hq,one_mul,abs_of_nonneg hx.1] at hl hu
  refine ⟨x,⟨?_,hl,hu⟩,crossing_secular a.positive hf⟩
  exact lt_of_le_of_ne hx.1 (by intro h; rw [← h] at hl; norm_num at hl)

theorem Tuned.roots (a : Tuned n d γ B) :
    ∃ x y, InBand n d B x ∧ InBand n d B y ∧ secular γ n d (γ*x) = 1 ∧
      secular γ n d (-(γ*y)) = 1 := by
  obtain ⟨x,hx,he⟩ := a.side (q := 1) (by simp)
  obtain ⟨y,hy,hf⟩ := a.side (q := -1) (by simp)
  simp only [one_mul,neg_mul,mul_neg] at he hf
  exact ⟨x,y,hx,hy,he,hf⟩

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
