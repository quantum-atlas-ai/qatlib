/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Below
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.WeakMark
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite and continuum detuning estimates in all dimensions at least three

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


variable {γ δ : ℝ} {w i : V n d} {r : ℕ}

/-- The all-time amplitude envelope deteriorates at most linearly in inverse detuning
above and below the finite critical value. -/
theorem response (hd : 3 ≤ d) (hg : 0 < γ) (w : V n d) (t : ℝ) :
    ‖signal γ w t‖ * Real.sqrt ((n:ℝ)^d) * |γ - latSum1 n d| ≤
      (2 * infraredFactor d + 4) * (γ + 1) := by
  have hh := mul_nonneg (infraredFactor_nonneg d) (by positivity : 0 ≤ γ + 1)
  rcases lt_or_ge (latSum1 n d) γ with hl|hl
  · rw [abs_of_pos (sub_pos.mpr hl)]
    have h := mul_le_mul_of_nonneg_right (above_critical γ w hl t) (sub_nonneg.mpr hl.le)
    rw [mul_assoc (2:ℝ),div_mul_cancel₀ _ (sub_pos.mpr hl).ne'] at h
    linarith
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hl)]
    obtain ⟨u,hu,hf⟩ := ground_exists γ n d hg
    have hs := mul_le_mul_of_nonneg_right (scaled_bound γ w hg hu hf t) (sub_nonneg.mpr hl)
    linarith [below_mass hd hg hu hf w]

variable {a : ℝ}

/-- A fixed separation from the continuum center entails half that separation
from the finite sum, uniformly in the choice of coupling. -/
theorem fixed_distance (hd : 3 ≤ d) (hn : d+1 < n)
    (hs : 6 * budget d ≤ a * n) (h : a ≤ |γ - continuum d|) :
    a/2 ≤ |γ - latSum1 n d| := by
  have he := first_moment_error hd hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (NeZero.pos n)
  have hl := le_self_pow₀ hn' (show d-2 ≠ 0 by omega)
  have h1 := (mul_le_mul_of_nonneg_right hl
    (abs_nonneg (latSum1 n d - continuum d))).trans he
  have ht : |latSum1 n d - continuum d| ≤ a/2 := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hn')
    linarith
  linarith [abs_sub_le γ (latSum1 n d) (continuum d)]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
