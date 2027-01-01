/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Paid
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.MomentBounds
public import Qatlib.Papers.SpatialSearch03.MainResults.Claims
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Probability and expected repetitions for the unitary evolution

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


theorem success_le_one (γ : ℝ) (w : V n d) (t : ℝ) : success γ w t ≤ 1 := by
  have h := normalized_applyGate (hamiltonianEvolution_unitary (H_hermitian γ w) t)
    (normalized_uniform (I := V n d) (by rw [volume]; exact pow_pos (NeZero.pos n) _))
  rw [success,signal,marked_inner]
  unfold Normalized at h
  rw [← h]
  exact single_le_sum (f := fun x => ‖(HamiltonianEvolution (H γ w) t *ᵥ Uniform (V n d)) x‖ ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ w)

/-- Independent repetitions with k trials give an exponential tail. -/
theorem repetition_success {p : ℝ} (hp : p ≤ 1) (k : ℕ) :
    1 - Real.exp (-((k : ℝ) * p)) ≤ repeatedSuccessProbability p k := by
  have h := pow_le_pow_left₀ (sub_nonneg.mpr hp) (Real.one_sub_le_exp_neg p) k
  rw [← Real.exp_nat_mul,mul_neg] at h
  exact sub_le_sub_left h 1

/-- A fixed number of trials for all marked sites and any prescribed error. -/
theorem repeat_uniform {γ t g C ε : ℝ} (hc : 0 < C) (hg : 1 ≤ g)
    (hε : 0 < ε) (he : ε < 1) (h : ∀ w : V n d, 1 ≤ C * g * success γ w t) :
    ∃ k : ℕ, (k : ℝ) ≤ (C * (-Real.log ε) + 1) * g ∧
      ∀ w : V n d, 1 - ε ≤ repeatedSuccessProbability (success γ w t) k := by
  let k := ⌈C * g * (-Real.log ε)⌉₊
  have hlog := neg_pos.mpr (Real.log_neg hε he)
  have hg0 := zero_lt_one.trans_le hg
  refine ⟨k,?_,fun w => ?_⟩
  · have hu := Nat.ceil_lt_add_one
      (show 0 ≤ C * g * (-Real.log ε) by positivity)
    unfold k
    linarith
  · refine le_trans ?_ (repetition_success (success_le_one γ w t) k)
    apply sub_le_sub_left
    rw [← Real.le_log_iff_exp_le hε]
    have hk : C * g * (-Real.log ε) ≤ (k : ℝ) := Nat.le_ceil _
    have hp : 0 ≤ success γ w t := sq_nonneg _
    linarith [mul_le_mul_of_nonneg_right hk hp,mul_le_mul_of_nonneg_right (h w) hlog.le]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
