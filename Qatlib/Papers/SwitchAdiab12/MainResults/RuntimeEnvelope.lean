/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.FiniteError
public import Qatlib.Papers.SwitchAdiab12.MainResults.RemainderEstimate

@[expose] public section

/-!
# From finite truncation to a gap-only error bound

The threshold in [ElgartHagedorn2012SwitchAdiab, Theorem I.2] is
uniform in the gap, with the Gevrey parameters held fixed. We give one
explicit choice of K and retain the exact integer minimizer of (IV.2).
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch

open Filter Set

open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable (A : Branch E)

open Evolution Truncation

/-- The optimized finite error envelope is bounded solely in terms of the
gap and uniform Gevrey parameters once the time threshold is met. -/
theorem optimized_envelope {α ρ g τ : ℝ} (hα : 1 ≤ α) (hρ : 0 < ρ)
    (hg : 0 < g) (hL : 1 ≤ -Real.log g) (ht : 0 < τ)
    (hτ : threshold α ρ * (g⁻¹) ^ 2 * |Real.log g| ^ (6 * α) ≤ τ) :
    envelope α ρ g τ (optimal α ρ g τ) ≤ error α ρ g := by
  rw [abs_of_nonpos (by linarith : Real.log g ≤ 0)] at hτ
  refine add_le_add (retained_sum hα hρ hg ht hL hτ) ?_
  rw [remainder_factor]
  exact (mul_le_of_le_one_left (comparison_pos α hρ hg ht _).le
    (pow_le_one₀ (by norm_num) (by norm_num))).trans (comparison_le hα hρ hg ht hL hτ)

/-- Given the original constants C and R, enlarge each to at least one as in
Section III. The resulting duration coefficient K is independent of the gap. -/
def timeConstant (α C R : ℝ) : ℝ := threshold α (2 * max 1 C * max 1 R)

/-- The explicit duration coefficient is positive for all Gevrey parameters. -/
theorem timeConstant_pos (α C R : ℝ) : 0 < timeConstant α C R :=
  threshold_pos α (by positivity)

private theorem enlarge {α C R : ℝ} (h : A.expansion.IsGevrey α C R) :
    A.expansion.IsGevrey α (max 1 C) (max 1 R) := by
  refine ⟨by positivity, by positivity, h.2.2.1, fun k hk s hs => ?_⟩
  have hC := h.1
  have hR := h.2.1
  refine (h.2.2.2 k hk s hs).trans ?_
  gcongr
  · exact le_max_right _ _
  · exact le_max_right _ _

/-- At every duration at least K g⁻² |log g|^(6α), with −log g at least
one, the transported projection obeys the same gap-only bound for all s in
[0,1]. This works for any multiplicity and every fixed positive C and R. -/
theorem projection_error {α C R τ : ℝ} (hα : 1 ≤ α) (h : A.expansion.IsGevrey α C R)
    (hL : 1 ≤ -Real.log A.gap)
    (hτ : timeConstant α C R * (A.gap⁻¹) ^ 2 * |Real.log A.gap| ^ (6 * α) ≤ τ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖transport A.H τ (A.P 0) s - A.P s‖ ≤
      error α (2 * max 1 C * max 1 R) A.gap := by
  have hg := A.gap_pos
  have hl : Real.log A.gap < 0 := by linarith
  have h₁ : A.gap ≤ 1 := (Real.log_neg_iff hg).mp hl |>.le
  have ht : 0 < τ := by
    have hk := timeConstant_pos α C R
    have ha := abs_pos.mpr hl.ne
    exact lt_of_lt_of_le (by positivity) hτ
  let ρ := 2 * max 1 C * max 1 R
  refine (A.finite_projection_error hα (le_max_left _ _) (le_max_left _ _) h₁
    (A.enlarge h) ht (optimal α ρ A.gap τ) hs).trans ?_
  exact optimized_envelope hα (by positivity) hg hL ht hτ

/-- Under the same threshold the state error is bounded by 1/L plus
ρ(4L)^(2α) exp(2−L), with L = −log g and ρ = 2 max(1,C) max(1,R). -/
theorem state_error {α C R τ : ℝ} (hα : 1 ≤ α) (h : A.expansion.IsGevrey α C R)
    (hL : 1 ≤ -Real.log A.gap)
    (hτ : timeConstant α C R * (A.gap⁻¹) ^ 2 * |Real.log A.gap| ^ (6 * α) ≤ τ)
    {v : E} (hv : ‖v‖ = 1) (he : A.H 0 v = A.energy 0 • v)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Metric.infDist (state A.H τ v s) (Set.range (A.P s)) ≤
      error α (2 * max 1 C * max 1 R) A.gap :=
  (A.state_error_le hv he τ s).trans (A.projection_error hα h hL hτ hs)

end Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch
