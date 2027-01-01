/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The inverse-square-root scale of the two slope corrections
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor

open Real

open Real Coherent Tunneling Triple ActionRate Filter
open StrongField (clip)
open Tracking (position factor scale)
open scoped Topology

variable {n i j k q : ℕ} {s t u v a b c r θ φ : ℝ}
  {x : ℕ → ℝ} {l : Filter ℕ} {U : Ultrafilter ℕ}
  {I J P : ℕ → ℕ} {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}

variable {L d σ H : ℝ}

/-- The coefficient H is fixed before taking n large. -/
def layerScale (H : ℝ) (n : ℕ) := √(H/n)

/-- Bounds used when replacing the actual scale by an abstract variable. -/
def Scale (H : ℝ) (n : ℕ) (d : ℝ) :=
  3 ≤ n ∧ 1 ≤ H ∧ 0 < d ∧ d ≤ 1 ∧ 1/(n:ℝ) ≤ d ∧ d^2 = H/n

/-- The actual layer scale always tends to zero. -/
theorem scale_limit (H : ℝ) : Tendsto (layerScale H) atTop (𝓝 0) := by
  simpa only [sqrt_zero] using! (mesh (le_refl (atTop : Filter ℕ)) H).sqrt

/-- All scale requirements hold for sufficiently large n. -/
theorem scale_eventually (hH : 1 ≤ H) :
    ∀ᶠ n : ℕ in atTop, Scale H n (layerScale H n) := by
  filter_upwards [eventually_ge_atTop 3,
    (scale_limit H).eventually (Iio_mem_nhds zero_lt_one)] with n hn hd
  have hh := zero_lt_one.trans_le hH
  have he : layerScale H n^2 = H/n := sq_sqrt (by positivity)
  have hp : 0 < layerScale H n := sqrt_pos.mpr (by positivity)
  have hu : layerScale H n ≤ 1 := le_of_lt hd
  refine ⟨hn,hH,hp,hu,?_,he⟩
  apply (div_le_div_of_nonneg_right hH (Nat.cast_nonneg (α := ℝ) n)).trans
  rw [← he,sq]
  exact mul_le_of_le_one_right hp.le hu

/-- A scale bound on the correction parameter is also a lower bound
on its square in lattice units. -/
theorem Scale.unit (h : Scale H n d) : 1/(n:ℝ) ≤ d^2 := by
  rw [h.2.2.2.2.2]
  exact div_le_div_of_nonneg_right h.2.1 (Nat.cast_nonneg n)

/-- Multiplication by n removes the square of the smoothing length. -/
theorem Scale.cancel (h : Scale H n d) : n*d^2 = H := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by have := h.1;omega)
  rw [h.2.2.2.2.2,mul_div_cancel₀ _ hn.ne']

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
