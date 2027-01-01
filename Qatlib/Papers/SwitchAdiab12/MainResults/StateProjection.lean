/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.TruncatedSeries

@[expose] public section

/-!
# A state projection and the projection of an entire energy level

The state notation on page 7 of [ElgartHagedorn2012SwitchAdiab] agrees
with (II.1) for a simple initial energy. At higher multiplicity it fails
already at time zero, while (II.6) still holds for the transported full
spectral projection.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch

open Evolution InnerProductSpace Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (A : Branch E)

/-- When the initial spectral projection is the projection onto v, the
transport of the entire eigenspace is the rank-one evolved-state projection. -/
theorem transport_pure {v : E} (h : A.P 0 = rankOne ℂ v v) (τ s : ℝ) :
    transport A.H τ (A.P 0) s = rankOne ℂ (state A.H τ v s) (state A.H τ v s) := by
  rw [transport, h, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    comp_rankOne, rankOne_comp]
  change rankOne ℂ (U A.H τ s v) (star (star (U A.H τ s)) v) = _
  rw [star_star]
  rfl

/-- The expansion with the pure-state projection on the left follows for
simple initial energy, with the same exact remainder at every order. -/
theorem pure_expansion {v : E} (h : A.P 0 = rankOne ℂ v v)
    (hs : Function.support (deriv A.H) ⊆ Icc (0 : ℝ) 1)
    {τ : ℝ} (hτ : τ ≠ 0) (N : ℕ) (s : ℝ) :
    rankOne ℂ (state A.H τ v s) (state A.H τ v s) =
      A.truncation τ N s - (τ⁻¹) ^ N •
      ∫ r in (0 : ℝ)..s, propagator A.H τ s r * deriv (A.B N) r * propagator A.H τ r s := by
  rw [← A.transport_pure h, A.equation_II_6 hs hτ N s]

/-- If the same initial energy has a second orthogonal unit vector w, the
pure-state projection differs by norm at least one from every truncation at
time zero. Thus the operator expansion with this left side fails in general. -/
theorem degenerate_obstruction {v w : E} (h : A.H 0 w = A.energy 0 • w)
    (hw : ‖w‖ = 1) (ho : inner ℂ v w = 0)
    (hs : Function.support (deriv A.H) ⊆ Icc (0 : ℝ) 1) (τ : ℝ) (N : ℕ) :
    1 ≤ ‖rankOne ℂ (state A.H τ v 0) (state A.H τ v 0) - A.truncation τ N 0‖ := by
  rw [state_initial A.smooth.continuous, A.truncation_initial hs]
  have he : A.P 0 w = w := ((A.isolated 0).fixes_iff w).mpr h
  have ht := (rankOne ℂ v v - A.P 0).le_opNorm w
  rwa [sub_apply, rankOne_apply, ho, zero_smul, zero_sub, norm_neg, he, hw, mul_one] at ht

end Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch
