/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.ReturnSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The nonnegative deficit in the recurrence for walk returns

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

open MeasureTheory

/-- Deficit in the comparison of consecutive return probabilities. -/
def returnGap (d k : ℕ) :=
  (2*(k:ℝ)+1)*(returnMoment d k - returnMoment d (k+1)) - d * returnMoment d (k+1)

/-- The contribution of the variance to a single even moment. -/
def varianceMoment (d k : ℕ) :=
  ∫ z : Torus d, walkSquare z ^ k * walkVariance z ∂angular d

/-- The continuous weight in a return moment is integrable. -/
theorem walkSquare_integrable (d k : ℕ) :
    Integrable (fun z : Torus d => walkSquare z ^ k) (angular d) :=
  angular_integrable ((walkSquare_continuous d).pow k)

/-- The variance integrand is continuous on the compact torus. -/
theorem weighted_variance_integrable (d k : ℕ) :
    Integrable (fun z : Torus d => walkSquare z ^ k * walkVariance z) (angular d) :=
  angular_integrable (((walkSquare_continuous d).pow k).mul (walkVariance_continuous d))

/-- The nonnegative error is exactly the weighted angular variance.
All integrands are finite trigonometric polynomials. -/
theorem returnGap_exact (d k : ℕ) [NeZero d] :
    returnGap d k = (2*(k:ℝ)+1)*varianceMoment d k := by
  have h0 : (∫ z : Torus d, ∑ i, slopeTerm i k z ∂angular d) = 0 := by
    rw [integral_finsetSum _ (fun i _ => angular_integrable (slopeTerm_continuous i k))]
    simp only [slopeTerm_mean,sum_const_zero]
  have h1 := walkSquare_integrable d k
  have h2 := walkSquare_integrable d (k+1)
  have h3 := weighted_variance_integrable d k
  have h4 : Integrable (fun z => walkSquare z^k - walkSquare z^(k+1)) (angular d) :=
    h1.sub h2
  have h5 : Integrable (fun z => walkSquare z^k - walkSquare z^(k+1) -
      walkSquare z^k * walkVariance z) (angular d) := h4.sub h3
  simp_rw [slopeTerm_sum] at h0
  rw [integral_const_mul,integral_sub (h2.const_mul (d:ℝ)) (h5.const_mul (2*(k:ℝ)+1)),
    integral_const_mul,integral_const_mul,integral_sub h4 h3,integral_sub h1 h2] at h0
  unfold returnGap returnMoment varianceMoment
  linarith

/-- The normalized moment ratio is bounded above by the zero-variance case. -/
theorem returnGap_nonneg (d k : ℕ) [NeZero d] : 0 ≤ returnGap d k := by
  rw [returnGap_exact]
  exact mul_nonneg (by positivity) (integral_nonneg fun z =>
    mul_nonneg (pow_nonneg (walkSquare_range z).1 k) (walkVariance_nonneg z))

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
