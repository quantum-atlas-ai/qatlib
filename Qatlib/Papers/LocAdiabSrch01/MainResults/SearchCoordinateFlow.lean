/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LocAdiabSrch01.MainResults.SearchCoordinates
public import Qatlib.Papers.LocAdiabSrch01.MainResults.SearchTrajectory
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Dynamics in the marked search plane

The Schrödinger equation under Eq. (11) of [RolandCerf2002] determines
the three coordinate derivatives directly. Dividing the diagonal energy
by the gap then gives an identity for the upper-level population. This
step keeps the speed of the clock explicit.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LocAdiabSrch01.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabaticFail05.MainResults
open GapSchedule
open scoped Matrix.Norms.L2Operator

variable {N : ℕ}

variable {R s t T : ℝ} {v : ℝ → QState (Fin 2)} {σ : ℝ → ℝ}

private theorem block_zero (R s : ℝ) (w : QState (Fin 2)) :
    (block R s *ᵥ w) 0 =
      ((1-(fieldZ R s:ℂ))*w 0 - (fieldX R s:ℂ)*w 1)/2 := by
  simp [block, reducedHam, Matrix.mulVec, dotProduct, Fin.sum_univ_two, fieldZ, fieldX,
    turnFactor]
  ring

private theorem block_one (R s : ℝ) (w : QState (Fin 2)) :
    (block R s *ᵥ w) 1 =
      ((1+(fieldZ R s:ℂ))*w 1 - (fieldX R s:ℂ)*w 0)/2 := by
  simp [block, reducedHam, Matrix.mulVec, dotProduct, Fin.sum_univ_two, fieldZ, fieldX,
    turnFactor]
  ring

/-- Coordinate velocities derived from the physical two-amplitude evolution. -/
theorem coordinate_motion
    (hv : Evolves (fun t => block R (σ t)) v T) (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun u => coherence (v u)) (-fieldZ R (σ t) * transverse (v t)) t ∧
    HasDerivAt (fun u => transverse (v u))
      (fieldZ R (σ t) * coherence (v t) - fieldX R (σ t) * imbalance (v t)) t ∧
    HasDerivAt (fun u => imbalance (v u)) (fieldX R (σ t) * transverse (v t)) t := by
  have h₀ := hasDerivAt_pi.mp (hv.equation t ht) 0
  have h₁ := hasDerivAt_pi.mp (hv.equation t ht) 1
  rw [Pi.smul_apply, smul_eq_mul, block_zero] at h₀
  rw [Pi.smul_apply, smul_eq_mul, block_one] at h₁
  have hp := h₁.star.mul h₀
  have hx := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hp).const_mul 2
  have hy := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hp).const_mul 2
  have hz := h₀.norm_sq.sub h₁.norm_sq
  refine ⟨?_, ?_, ?_⟩
  · convert! hx using 1
    simp [transverse, Complex.mul_im, Complex.mul_re, RCLike.star_def, div_eq_mul_inv]
    ring
  · convert! hy using 1
    simp [coherence, imbalance, Complex.mul_im, Complex.mul_re, RCLike.star_def, div_eq_mul_inv,
      Complex.sq_norm, Complex.normSq_apply]
    ring
  · convert! hz using 1
    simp [transverse, Complex.inner, Complex.mul_im, Complex.mul_re, div_eq_mul_inv]
    ring

/-- Rate of change of the spectral gap along any differentiable clock. -/
theorem gap_rate (hR : 1 < R) {d : ℝ} (hσ : HasDerivAt σ d t) :
    HasDerivAt (fun u => gap R (σ u))
      (2 * ((R-1)/R) * (2*σ t-1) * d / gap R (σ t)) t := by
  have hp := gapSq_pos (s := σ t) hR
  have hg : HasDerivAt (fun u => gapSq R (σ u))
      (4 * ((R-1)/R) * (2*σ t-1) * d) t := by
    convert! (((hσ.mul (hσ.const_sub 1)).const_mul (4 * ((R-1)/R))).const_sub 1) using 1
    ring
  convert! hg.sqrt hp.ne' using 1
  unfold gap
  ring

private theorem mass_rate_algebra {a b c d g w x y z k : ℝ}
    (hg : 0 < g) (h : g^2 = a^2+b^2) (hr : g*w = a*c+b*d)
    (hk : a*d-b*c = 2*k) :
    -(((d*z + b*(a*y) + (c*x + a*(-b*y)))*g - (b*z+a*x)*w) / g^2) / 2 =
      k / g^3 * (b*x-a*z) := by
  field_simp
  linear_combination -(d*z+c*x)*h + (b*z+a*x)*hr + (b*x-a*z)*hk

/-- Exact time derivative of the high-energy population. The same identity
applies to both the local and linear schedules. -/
theorem leakage_rate (hR : 1 < R) {d : ℝ} (hσ : HasDerivAt σ d t)
    (hv : Evolves (fun t => block R (σ t)) v T) (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun u => leakage R (σ u) (v u))
      (turnFactor R * d / gap R (σ t)^3 *
        (fieldZ R (σ t) * coherence (v t) - fieldX R (σ t) * imbalance (v t))) t := by
  obtain ⟨hx, _, hz⟩ := coordinate_motion hv ht
  have h₁ : HasDerivAt (fun u => fieldX R (σ u)) (-(2*d)*turnFactor R) t := by
    convert! (((hσ.const_sub 1).const_mul 2).mul_const (turnFactor R)) using 1
    ring
  have h₂ : HasDerivAt (fun u => fieldZ R (σ u)) (2*d*((R-1)/R)) t := by
    convert! ((((hσ.const_sub 1).const_mul 2).mul_const ((R-1)/R)).const_sub 1) using 1
    ring
  have hg : 0 < gap R (σ t) := Real.sqrt_pos.mpr (gapSq_pos hR)
  have h := gap_rate hR hσ
  have he := ((((h₂.mul hz).add (h₁.mul hx)).div h hg.ne').const_sub 1).div_const 2
  have hs : gap R (σ t)^2 = fieldX R (σ t)^2 + fieldZ R (σ t)^2 := by
    rw [gap, Real.sq_sqrt (gapSq_pos hR).le, field_length hR]
  have heq : (fun u => gap R (σ u)^2) =
      fun u => fieldX R (σ u)^2 + fieldZ R (σ u)^2 := by
    funext u
    rw [gap, Real.sq_sqrt (gapSq_pos hR).le, field_length hR]
  have h' := (h.fun_pow 2)
  rw [heq] at h'
  have hr := h'.unique ((h₁.pow 2).add (h₂.pow 2))
  convert! he using 1
  symm
  apply mass_rate_algebra hg hs
  · norm_num at hr
    linarith only [hr]
  · unfold fieldX fieldZ
    ring

end Qatlib.Papers.LocAdiabSrch01.MainResults.Search
