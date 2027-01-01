/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.LineWidth
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Nonpositive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A time-uniform success bound on the periodic chain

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


variable {γ : ℝ}

/-- At positive coupling the amplitude at the marked site on the cycle
is bounded by a constant times the initial amplitude, uniformly in time.
Both the size and the coupling may vary. -/
theorem line_signal (hg : 0 < γ) (w : V n 1) (t : ℝ) :
    ‖signal γ w t‖ * Real.sqrt (n : ℝ) ≤ 12 * boxFactor 1 ^ 2 := by
  obtain ⟨δ,hd,hf⟩ := ground_exists γ n 1 hg
  obtain ⟨r,hr,hrn,hu,hl⟩ := width_exists (n := n) (le_max_right γ 1) hd
    (depth_le_one hg hd hf)
  have he := box_mass γ w hg hd hf (positiveBox n 1 r)
    (fun _ hm => energy_in_box γ (le_max_left γ 1) hrn hl.le
      (le_max_of_le_left hg.le) hm)
  rw [positiveBox_card _ hrn,pow_one] at he
  have hb := scaled_bound γ w hg hd hf t
  rw [pow_one] at hb
  have ha := mul_le_mul_of_nonneg_right (line_depth hg hd hf hr hrn hu)
    (lowMass_nonneg γ w)
  unfold boxFactor
  linarith

/-- A single observation on the chain has probability at most C/N even
with arbitrary real coupling. For nonpositive rates energy conservation
already gives the sharper coefficient one. -/
theorem line_probability (γ : ℝ) (w : V n 1) (t : ℝ) :
    (n:ℝ) * success γ w t ≤ (12 * boxFactor 1 ^ 2)^2 := by
  rcases le_or_gt γ 0 with hg|hg
  · have h := nonpositive_rate hg w t
    rw [pow_one] at h
    refine h.trans (one_le_pow₀ ?_)
    linarith [one_le_pow₀ (boxFactor_ge 1) (n:=2)]
  · have h := pow_le_pow_left₀ (by positivity) (line_signal hg w t) 2
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_comm] at h
    exact h

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
