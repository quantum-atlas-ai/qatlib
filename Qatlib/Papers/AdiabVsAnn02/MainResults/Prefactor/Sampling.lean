/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Corrected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sampling the regularized phase on the physical grid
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

/-- Both adjacent rows lie in the computational band whenever the
current row is in its central half and the grid step is short enough. -/
theorem neighbors (hc : 0 < c) (he : 1/(n:ℝ) ≤ c) (hu : position n i ∈ band (2*c)) :
    0 < i ∧ position n (i-1) ∈ band c ∧ position n i ∈ band c ∧ position n (i+1) ∈ band c := by
  obtain ⟨h₁,h₂⟩ := hu
  have hi : 0 < i := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,position,Nat.cast_zero,zero_div] at h₁
    linarith only [h₁,hc]
  have h₃ := position_step n (i-1)
  rw [Nat.sub_add_cancel hi] at h₃
  rw [position_step n i]
  refine ⟨hi,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,he,hc,show 0 ≤ 1/(n:ℝ) by positivity]

/-- Each grid increment of the corrected exponent equals a slope
value at a point no farther than one grid step from either argument. -/
theorem sample (q : ℕ) (ht : t < 1) (a b : ℝ) (h : Scale H n d)
    (σ : ℝ) (hc : 0 < c) (hu : position n i ∈ band c) (hv : position n (i+1) ∈ band c) :
    ∃ z ∈ band c,
      travel q t a b d σ n (i+1)-travel q t a b d σ n i = incline q t a b d σ z ∧
      |z-position n i| ≤ 1/n ∧ |z-position n (i+1)| ≤ 1/n := by
  obtain ⟨z,hz,he,h₁,h₂⟩ := mean_point
    (fun _ hx => adjusted_deriv q ht a b h.2.2.1 σ (interior hc hx)) hu hv
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by have := h.1;omega)
  have hs : position n (i+1)-position n i = 1/(n:ℝ) := by
    rw [position_step,add_sub_cancel_left]
  rw [hs,abs_of_pos (by positivity : 0 < 1/(n:ℝ))] at h₁ h₂
  refine ⟨z,hz,?_,h₁,h₂⟩
  rw [travel,travel,← mul_sub,he,hs]
  field_simp

/-- The correction to the unmodified exponent makes each increasing
step strictly positive, including at the two contacts. -/
theorem step_lower (q : ℕ) (ht : t < 1) (hc : Admissible a b c)
    (h : Scale H n d) (hu : position n i ∈ band c) (hv : position n (i+1) ∈ band c) :
    1/(2*(n:ℝ)) ≤ travel q t a b d 1 n (i+1)-travel q t a b d 1 n i := by
  obtain ⟨z,hz,he,_⟩ := sample q ht a b h 1 hc.1 hu hv
  have hu' := interior hc.1 hz
  have hb : nearest a b z ≤ 1 :=
    (min_le_left _ _).trans (unit_distance hu' (interior hc.1 hc.wells.1))
  have hm := (shield_bounds h.2.2.1 a b z).1
  have hh := h.unit.trans ((shield_lower h.2.2.1 a b z).trans
    (mul_le_mul_of_nonneg_left (show d+nearest a b z ≤ 2 by linarith only [h.2.2.2.1,hb]) hm.le))
  rw [he,incline,one_mul,show 1/(2*(n:ℝ)) = (1/n)/2 by ring]
  linarith only [hh,momentum_nonneg q ht hu']

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
