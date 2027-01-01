/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.ClockBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A single uniform time with matched probabilities and a repetition budget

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


variable {γ B D g : ℝ}

/-- A finite search guarantee at parameter g. The same duration t and repetition
count work for every marked site. The upper success bound quantifies over all durations. -/
def Guarantee (n d : ℕ) [NeZero n] (γ g B D : ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧
    clock n d g ≤ 4 * (B+1) * D^2 * t ∧
    t ≤ (5*B+4) * Real.pi * D^2 * clock n d g ∧
    (∀ w : V n d, 1 ≤ loss B ^ 2 * D^3 * g * success γ w t) ∧
    (∀ (w : V n d) (u : ℝ), success γ w u * g ≤ (4*(B+1))^2 * D^3) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ k : ℕ,
      (k : ℝ) ≤ (loss B ^ 2 * D^3 * (-Real.log ε) + 1) * g ∧
      (k : ℝ) * t ≤ (loss B ^ 2 * D^3 * (-Real.log ε) + 1) *
        ((5*B+4) * Real.pi * D^2) * (g * clock n d g) ∧
      ∀ w : V n d, 1 - ε ≤ repeatedSuccessProbability (success γ w t) k

theorem Tuned.guarantee (a : Tuned n d γ B) (p : Profile n d γ g D) :
    Guarantee n d γ g B D := by
  obtain ⟨t,ht,hl,hu,hp,hq⟩ := a.schedule
  have htime := clock_upper p a.window ht.le hu
  have hprob := fun w => success_lower p w (hp w)
  refine ⟨t,ht,clock_lower p a.window ht.le hl,htime,hprob,
    fun w u => success_upper p a.window a.positive w (hq w u),?_⟩
  intro ε he hε
  obtain ⟨k,hk,hk'⟩ := repeat_uniform
    (mul_pos (sq_pos_of_pos (loss_pos a.window)) (pow_pos p.Dpos 3)) p.gpos he hε hprob
  refine ⟨k,hk,?_,hk'⟩
  refine (mul_le_mul hk htime ht.le ((Nat.cast_nonneg k).trans hk)).trans_eq ?_
  ring

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
