/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.AdiabaticFail05.MainResults.TwoLevelPath
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Evolution equation for the corrected transition amplitude

On a fixed gapped path, the correction in the integration by parts
argument of [FarhiGoldstoneGutmannNagaj2008], Appendix A, cancels the
ground-state contribution proportional to the runtime. All remaining
terms of that size rotate a scalar amplitude without changing its norm.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabaticFail05.MainResults.TwoLevelPath

open Matrix Filter Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Papers.AdiabLimit07.MainResults
open scoped Topology ContDiff

variable (P : TwoLevelPath) {ψ : ℝ → QState Bool} {T s : ℝ}

/-- The rescaled Hamiltonian in the Appendix A Schrödinger equation. -/
def scaled (T s : ℝ) : Matrix Bool Bool ℂ := (T : ℂ) • P.ham s

/-- A solution starting in the ground state has norm one at every time. -/
theorem normalized (hψ : Evolves (P.scaled T) ψ 1) (h₀ : ψ 0 = P.ground 0)
    (hs : s ∈ Set.Icc (0:ℝ) 1) : Normalized (ψ s) := by
  refine hψ.normalized (fun u hu => ?_) ?_ hs
  · exact (P.hermitian u (Set.Ioo_subset_Icc_self hu)).smul (by simp [IsSelfAdjoint, RCLike.star_def])
  · rw [h₀]
    exact P.ground_norm _ (Set.left_mem_Icc.mpr zero_le_one)

/-- The physical excited-state amplitude multiplied by `iT`, plus its
ground-state correction from integration by parts. -/
def corrected (T : ℝ) (ψ : ℝ → QState Bool) (s : ℝ) : ℂ :=
  Complex.I * T * QInner (P.excited s) (ψ s) + P.coupling s * QInner (P.ground s) (ψ s)

/-- A remainder containing the derivative of the coupling but no explicit
factor of the runtime. -/
def forcing (ψ : ℝ → QState Bool) (s : ℝ) : ℂ :=
  deriv P.coupling s * QInner (P.ground s) (ψ s) +
    P.coupling s * (QInner (deriv P.ground s) (ψ s) - P.phaseRate s * QInner (P.ground s) (ψ s))

private theorem eigen_overlap {u : ℝ → QState Bool} {e : ℝ}
    (hs : s ∈ Set.Ioo (0:ℝ) 1) (hψ : Evolves (P.scaled T) ψ 1)
    (hu : DifferentiableAt ℝ u s) (he : P.ham s *ᵥ u s = (e:ℂ) • u s) :
    HasDerivAt (fun t => QInner (u t) (ψ t))
      (QInner (deriv u s) (ψ s) - Complex.I * T * e * QInner (u s) (ψ s)) s := by
  have hmove := inner_mulVec_left_rect (P.ham s) (u s) (ψ s)
  rw [(P.hermitian s (Set.Ioo_subset_Icc_self hs)).eq, he] at hmove
  change QInner ((e:ℂ) • u s) (ψ s) = QInner (u s) (P.ham s *ᵥ ψ s) at hmove
  rw [AdiabLimit07.MainResults.inner_smul_left, RCLike.star_def, Complex.conj_ofReal] at hmove
  have hd := overlap_derivative hu.hasDerivAt (hψ.equation s hs)
  rw [scaled, smul_mulVec, AdiabLimit07.MainResults.inner_smul_right,
    AdiabLimit07.MainResults.inner_smul_right, ← hmove] at hd
  convert hd using 1
  ring

private theorem frame_change (hs : s ∈ Set.Icc (0:ℝ) 1) (w : QState Bool) :
    QInner (deriv P.excited s) w =
      -(P.coupling s * ((P.high s - P.low s : ℝ) : ℂ)) * QInner (P.ground s) w +
        P.phaseRate s * QInner (P.excited s) w := by
  have hg : ((P.high s - P.low s : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_pos.mpr (P.positive s hs)).ne'
  conv_lhs => rw [← P.resolve hs w]
  rw [AdiabLimit07.MainResults.inner_add_right, AdiabLimit07.MainResults.inner_smul_right,
    AdiabLimit07.MainResults.inner_smul_right, phaseRate, coupling, div_mul_cancel₀ _ hg]
  ring

/-- The exact corrected amplitude has a purely imaginary coefficient times
itself and a bounded forcing term. This follows from the two eigenvalue
equations and the actual Schrödinger equation. -/
theorem corrected_derivative (hψ : Evolves (P.scaled T) ψ 1) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (P.corrected T ψ)
      ((P.phaseRate s - Complex.I * T * P.high s) * P.corrected T ψ s + P.forcing ψ s) s := by
  have hc := Set.Ioo_subset_Icc_self hs
  have hv := P.eigen_overlap hs hψ ((P.excited_smooth s hc).differentiableAt (by norm_num))
    (P.excited_eigen s hc)
  have hu := P.eigen_overlap hs hψ ((P.ground_smooth s hc).differentiableAt (by norm_num))
    (P.ground_eigen s hc)
  have hf := ((P.coupling_smooth hc).differentiableAt (by norm_num)).hasDerivAt
  have hd := (hv.const_mul (Complex.I * T)).add (hf.mul hu)
  rw [P.frame_change hc, Complex.ofReal_sub] at hd
  convert hd using 1
  · rfl
  unfold forcing corrected
  ring

/-- All coefficients in the forcing bound are independent of `T`. The
only information needed about the evolving state here is normalization. -/
theorem forcing_le (hs : s ∈ Set.Icc (0:ℝ) 1) (hψ : Normalized (ψ s)) :
    ‖P.forcing ψ s‖ ≤ P.remainderBound s := by
  have h₁ : ‖QInner (P.ground s) (ψ s)‖ ≤ 1 := by
    have h := inner_norm_le (P.ground s) (ψ s)
    rwa [show nrmSq (P.ground s) = 1 from P.ground_norm s hs, show nrmSq (ψ s) = 1 from hψ,
      Real.sqrt_one, mul_one] at h
  have h₂ : ‖QInner (deriv P.ground s) (ψ s)‖ ≤ Real.sqrt (nrmSq (deriv P.ground s)) := by
    have h := inner_norm_le (deriv P.ground s) (ψ s)
    rwa [show nrmSq (ψ s) = 1 from hψ, Real.sqrt_one, mul_one] at h
  unfold forcing remainderBound
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  refine add_le_add (mul_le_of_le_one_right (norm_nonneg _) h₁)
    (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h₂ ?_)) (norm_nonneg _))
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) h₁

/-- The correction is continuous up to both endpoints. -/
theorem corrected_continuous (hψ : Evolves (P.scaled T) ψ 1) :
    ContinuousOn (P.corrected T ψ) (Set.Icc 0 1) := by
  have hi (u : ℝ → QState Bool) (hu : ContinuousOn u (Set.Icc 0 1)) :
      ContinuousOn (fun t => QInner (u t) (ψ t)) (Set.Icc 0 1) := by
    refine continuousOn_finsetSum (Finset.univ : Finset Bool)
      (f := fun i t => star (u t i) * ψ t i) (fun i _ => ?_)
    exact ((continuous_apply i).comp_continuousOn hu).star.mul
      ((continuous_apply i).comp_continuousOn hψ.continuous)
  have hv := hi P.excited fun t ht => (P.excited_smooth t ht).continuousAt.continuousWithinAt
  have hu := hi P.ground fun t ht => (P.ground_smooth t ht).continuousAt.continuousWithinAt
  have hf : ContinuousOn P.coupling (Set.Icc 0 1) :=
    fun _ ht => (P.coupling_smooth ht).continuousAt.continuousWithinAt
  exact (continuousOn_const.mul hv).add (hf.mul hu)

end Qatlib.Papers.AdiabaticFail05.MainResults.TwoLevelPath
