/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Elapsed
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Projector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exponential tracking time in the full physical Hilbert space

The projection error is measured at all elapsed times, for the
unmodified linear interpolation and the prescribed initial state.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

open Filter

/-- Exponential time follows even with an arbitrary full complex
ground-space comparison vector at each instant. -/
theorem whole_time (hq : 3 ≤ q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      ∀ T : ℝ, 0 < T → Follows q n T ε → exp ((n:ℝ)/16320204) ≤ T := by
  obtain ⟨ε,hε,h⟩ := state_time hq
  let η := min (ε/2) (1/2)
  have hp : 0 < η := lt_min (half_pos hε) (by norm_num)
  have hl : η ≤ ε/2 := min_le_left _ _
  have hu : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨η,hp,?_⟩
  filter_upwards [h,eventually_ge_atTop 3] with n hn h₀
  intro T hT ht
  apply hn T hT
  intro s hs
  obtain ⟨x,hx,c,hc,he⟩ := restrict_tracking hq h₀ hT hu ht s hs
  exact ⟨x,hx,c,hc,he.trans (by linarith only [hl])⟩

/-- Section 4 tracking obstruction for every fixed integer penalty
q ≥ 3. This compares the actual full state with its own instantaneous
spectral projection onto the full complex ground eigenspace. -/
theorem projection_time (hq : 3 ≤ q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, 0 < T →
      (∀ t ∈ Set.Icc (0:ℝ) T,
        ‖projector q n (t/T) (elapsed q n T t)-elapsed q n T t‖ ≤ ε) →
      exp ((n:ℝ)/16320204) ≤ T := by
  obtain ⟨ε,hε,h⟩ := whole_time hq
  refine ⟨ε,hε,?_⟩
  filter_upwards [h] with n hn
  intro T hT ht
  apply hn T hT
  intro t h₀
  exact ⟨_,projected _ _ _ _,(norm_sub_rev _ _).trans_le (ht _ h₀)⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
