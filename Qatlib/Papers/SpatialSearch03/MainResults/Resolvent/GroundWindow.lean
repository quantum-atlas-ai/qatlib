/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.RootBrackets
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PlanarTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Two-sided bounds for the ground energy and all-time signal

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}

open Real
variable [NeZero n] {γ B c C L : ℝ}

/-- Ground energy in the interval dictated by the scale L/n².
The estimates include the actual eigensystem and the readout at every time. -/
def GroundWindow (n d : ℕ) [NeZero n] (γ L c C : ℝ) : Prop :=
  0 < γ ∧ 0 < L ∧ ∃ δ : ℝ, 0 < δ ∧ secular γ n d (-δ) = 1 ∧
    c * L ≤ (n:ℝ)^2 * δ ∧ (n:ℝ)^2 * δ ≤ C * L ∧
    ∀ w : V n d, (∃ i, level γ w i = -δ ∧ ∀ l, l ≠ i → 0 < level γ w l) ∧
      ∀ t : ℝ, ‖signal γ w t‖ ≤ 2 * Real.sqrt ((n:ℝ)^d) * δ - (Real.sqrt ((n:ℝ)^d))⁻¹

theorem GroundCoordinate.window {z k : ℝ} (h : GroundCoordinate n d γ z)
    (hk : 0 < k) (hl : 0 < L) (hg : k*L/2 ≤ γ ∧ γ ≤ 2*k*L)
    (hc : 0 < c) (hz : c ≤ -z ∧ -z ≤ C) :
    GroundWindow n d γ L (2 * π^2 * k * c) (8 * π^2 * k * C) := by
  have hp : 0 < γ := lt_of_lt_of_le (by positivity) hg.1
  let δ := -scaledLevel n γ z
  have hd : 0 < δ := neg_pos.mpr (scaledLevel_neg hp h.1)
  have hf : secular γ n d (-δ) = 1 := by
    rw [show -δ = scaledLevel n γ z by simp [δ]]
    exact (groundCoordinate_iff hp h.1).mp h
  have hn := NeZero.pos n
  have he : (n:ℝ)^2 * δ = 4*π^2 * (γ*(-z)) := by
    unfold δ scaledLevel
    field_simp
  refine ⟨hp,hl,δ,hd,hf,?_,?_,?_⟩
  · rw [he]
    have hh := mul_le_mul hg.1 hz.1 hc.le hp.le
    linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg π)]
  · rw [he]
    have hh := mul_le_mul hg.2 hz.2 (neg_nonneg.mpr h.1.le) (by positivity)
    linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg π)]
  · intro w
    refine ⟨by simpa [δ] using h.spectrum hp w,?_⟩
    intro t
    refine (signal_upper γ w hp hd hf t).trans ?_
    have he := mul_le_mul_of_nonneg_left (lowMass_le γ w)
      (show 0 ≤ 2 * Real.sqrt ((n:ℝ)^d) * δ by positivity)
    linarith

/-- The bound applies uniformly before the actual detuning and marked point
are chosen. -/
theorem bounded_ground_window (hd : 2 ≤ d) (hu : d ≤ 3) (B : ℝ) {k : ℝ} (hk : 0 < k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ γ L : ℝ,
      0 < L → k*L/2 ≤ γ ∧ γ ≤ 2*k*L →
      |scaledDetuning n d γ| ≤ B → GroundWindow n d γ L c C := by
  obtain ⟨u,v,hu',hv,N,hN⟩ := bounded_ground_coordinate hd hu B
  refine ⟨2*π^2*k*u,8*π^2*k*v,by positivity,by positivity,N,?_⟩
  intro n hn inst γ L hl hg hb
  have hp : 0 < γ := lt_of_lt_of_le (by positivity) hg.1
  obtain ⟨z,hz,_⟩ := groundCoordinate_exists n d hp
  exact hz.window hk hl hg hu' (hN n hn γ z hb hz)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
