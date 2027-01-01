/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushStationary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Quadratic separation from the scalar minimum on the full certified band

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

/-- With uniformly controlled second differences, one nearby exterior test
certifies positive quadratic growth throughout the entire band. -/
theorem Fit.growth (h : Fit a r) (ha : separation a = leading) (hb : Band b) :
    leading+0.0064*(b-a)^2 ≤ separation b := by
  by_cases he : b = a
  · simp [he,ha]
  have hr := h.stationary ha
  subst r
  obtain ⟨c,hc,hne,hd,hs⟩ := nearby ha
  have hu : 0.017 ≤ divided a 0 c := by
    rw [divided,le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))]
    linarith only [SectionTest.leading_interval.2,ha,hd,hs]
  have ht : 0.0064 ≤ divided a 0 b := by linarith only [hu,h.compare c b hc hb hne he]
  rw [divided,le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr he))] at ht
  linarith only [ht,ha]

/-- A converging family of auxiliary spectra gives the quantitative stiffness
needed to minimize the first correction without changing the second coefficient. -/
theorem Sequence.growth (S : Sequence) (ha : separation a = leading) (hb : Band b) :
    leading+0.0064*(b-a)^2 ≤ separation b := by
  obtain ⟨r,hr⟩ := S.fit (in_band ha)
  exact hr.growth ha hb

/-- The minimizer of the scalar problem is unique on the whole detuning line. -/
theorem Sequence.unique (S : Sequence) (ha : separation a = leading) (hb : separation b = leading) :
    b = a := by
  by_contra he
  have ht := S.growth ha (in_band hb)
  linarith only [ht,hb,sq_pos_of_ne_zero (sub_ne_zero.mpr he)]

/-- The estimate also distinguishes physical time offsets, using the nonzero
coefficient of the quadratic term in the limiting model. -/
theorem Sequence.unique_time (S : Sequence) (ha : splitting α = leading)
    (hb : splitting β = leading) : β = α := by
  have h₀ : separation (secondPower*α) = leading := by rwa [separation_eq,time_value]
  have h₁ : separation (secondPower*β) = leading := by rwa [separation_eq,time_value]
  exact mul_left_cancel₀ second_neg.ne (S.unique h₀ h₁)

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
