/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Regimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Detuning controls the coupling and the first pole

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix Claims
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]

variable {γ B D g A : ℝ}

/-- An interval of half-width A√(g/N) around the exact finite first moment. -/
def Near (n d : ℕ) [NeZero n] (γ g A : ℝ) : Prop :=
  |(n : ℝ)^d * (γ - latSum1 n d)| ≤ A * clock n d g

theorem Ambient.profile (p : Ambient n d g D) (h : Near n d γ g A)
    (hsize : (A*D)^2 * g ≤ (n : ℝ)^d) : Profile n d γ g D := by
  have hd := zero_lt_one.trans_le p.c
  have hn := volume_pos n d
  have hg := zero_lt_one.trans_le p.gpos
  have he : D * (A * clock n d g) ≤ (n : ℝ)^d := by
    apply le_of_sq_le_sq _ hn.le
    rw [mul_pow,mul_pow,clock,Real.sq_sqrt (mul_nonneg hn.le hg.le)]
    linarith [mul_le_mul_of_nonneg_right hsize hn.le]
  have hb := (mul_le_mul_of_nonneg_left h hd.le).trans he
  rw [abs_mul,abs_of_pos hn,mul_left_comm D] at hb
  have h1 := le_of_mul_le_mul_left (hb.trans_eq (mul_one _).symm) hn
  have hr : |D * (γ - latSum1 n d)| ≤ 1 := by
    rw [abs_mul,abs_of_pos hd]
    exact h1
  have hl : 1 ≤ D * γ := by linarith [(abs_le.mp hr).1,p.first_lo]
  refine ⟨p.c,p.gpos,hl,?_,p.second_lo,p.second_hi⟩
  apply le_of_mul_le_mul_left _ hd
  linarith [(abs_le.mp hr).2,mul_le_mul_of_nonneg_left p.first_hi hd.le,p.c]

theorem Ambient.wide (p : Ambient n d g D)
    (hs : D * (B+1)^2 * (n : ℝ)^4 ≤ (n : ℝ)^d * g) :
    (B+1) * (n : ℝ)^2 ≤ width n d := by
  have hd := zero_lt_one.trans_le p.c
  apply le_of_sq_le_sq _ (show 0 ≤ width n d from Real.sqrt_nonneg _)
  apply le_of_mul_le_mul_left _ hd
  rw [width_sq_volume,mul_pow,← pow_mul,show (2:ℕ)*2=4 by decide]
  linarith [mul_le_mul_of_nonneg_left p.second_lo (volume_pos n d).le]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
