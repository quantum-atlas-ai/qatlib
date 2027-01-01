/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.JoinTracking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Accuracy choices shared by the two planar speeds

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
This is an independent analysis of the varying-rate proposal in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Sweep

open Finset Filter Resolvent
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n] {y : ℝ}

/-- A single positive slowdown compatible with both coordinate sweeps. -/
def planarPace (L ε σ : ℝ) := 12*pathBound 2*(1+L)/ε + 2/σ

/-- The chosen slowdown controls each correction group and the speed
of both segments. -/
theorem planarPace_control {L ε σ : ℝ} (hl : 1 ≤ L) (he : 0 < ε) (hs : 0 < σ) :
    0 < planarPace L ε σ ∧ 2/planarPace L ε σ ≤ σ ∧
      3*(pathBound 2*(1+L)/planarPace L ε σ) ≤ ε/4 := by
  have hp := pathBound_pos 2
  have hk : 0 < planarPace L ε σ := by unfold planarPace; positivity
  refine ⟨hk,?_,?_⟩
  · have h : 2/σ ≤ planarPace L ε σ := le_add_of_nonneg_left (by positivity)
    rw [div_le_iff₀ hk,mul_comm]
    exact (div_le_iff₀ hs).mp h
  · have h : 12*pathBound 2*(1+L)/ε ≤ planarPace L ε σ :=
      le_add_of_nonneg_right (by positivity)
    rw [← mul_div_assoc,div_le_iff₀ hk]
    linarith [(div_le_iff₀ he).mp h]

/-- The gain g cancels the factor by which the first descent is sped
up. The length bound Y ≤ Ln then controls the first group of errors. -/
theorem planar_first_cost {L K g Y : ℝ} (hk : 0 < K) (hg : 0 < g) (hy : Y ≤ L*n) :
    pathBound 2/g*(1+Y)/(K*n/g) ≤ pathBound 2*(1+L)/K := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (NeZero.pos n)
  have hp := pathBound_pos 2
  field_simp
  linarith [mul_le_mul_of_nonneg_left (by linarith : 1+Y ≤ (1+L)*n) hp.le]

/-- One quarter of the tolerance each for the ramp, the initial
profile tail and the two groups of dynamical error terms. -/
theorem planar_loss {L K ε g Y Z : ℝ}
    (he : 0 < ε) (hl : L = 1+8/ε) (hg : 0 < g) (hk : 0 < K)
    (hc : 3*(pathBound 2*(1+L)/K) ≤ ε/4) (hy : Y ≤ L*n) (hz : 0 < Z) :
    wholeLoss n 2 (ε/4*n) L g Y Z (K*n/g) (K*(1+Z)) ≤ ε := by
  have hp := pathBound_pos 2
  have hn := (Nat.cast_pos.mpr (NeZero.pos n) : 0 < (n:ℝ))
  have hl' : 0 < L := by rw [hl]; positivity
  have h1 : 2/L ≤ ε/4 := by
    rw [div_le_iff₀ hl',hl]
    field_simp
    linarith
  have h2 : pathBound 2*(1+Z)/(K*(1+Z)) ≤ pathBound 2*(1+L)/K := by
    rw [mul_div_mul_right _ _ (by positivity : 1+Z ≠ 0)]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hp.le
      (le_add_of_nonneg_right hl'.le)) hk.le
  rw [wholeLoss,firstLoss,Real.sqrt_sq hn.le,mul_div_cancel_right₀ _ hn.ne']
  linarith [planar_first_cost hk hg hy]

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
