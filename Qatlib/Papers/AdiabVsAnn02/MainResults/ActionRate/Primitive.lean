/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Momentum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A phase primitive on the interior weight interval
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open intervalIntegral

/-- Integrate the eikonal phase from the central layer. The same primitive
can be evaluated at both wells and anywhere between them. -/
def primitive (q : ℕ) (s u : ℝ) := ∫ r in (1/2:ℝ)..u, momentum q s r

/-- Derivative of the primitive including possible zeroes of the phase. -/
theorem primitive_deriv (q : ℕ) (hs : s < 1) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (primitive q s) (momentum q s u) u := by
  have hc := momentum_cont q hs
  exact integral_hasDerivAt_right (ContinuousOn.intervalIntegrable
    (hc.mono (Set.ordConnected_Ioo.uIcc_subset (by norm_num : 1/2 ∈ Set.Ioo (0:ℝ) 1) hu)))
    (hc.stronglyMeasurableAtFilter isOpen_Ioo _ hu) (hc.continuousAt (isOpen_Ioo.mem_nhds hu))

/-- The primitive is continuous on the entire open interval. -/
theorem primitive_cont (q : ℕ) (hs : s < 1) :
    ContinuousOn (primitive q s) (Set.Ioo (0:ℝ) 1) :=
  fun _ hu => (primitive_deriv q hs hu).continuousAt.continuousWithinAt

/-- Forward differences of the primitive are nonnegative. -/
theorem primitive_mono (q : ℕ) (hs : s < 1) :
    MonotoneOn (primitive q s) (Set.Ioo (0:ℝ) 1) := by
  intro a ha b hb hab
  have h := Set.ordConnected_Ioo.uIcc_subset ha hb
  have hi := ((momentum_cont q hs).mono h).intervalIntegrable (μ := MeasureTheory.volume)
  have he := integral_eq_sub_of_hasDerivAt (fun _ hd => primitive_deriv q hs (h hd)) hi
  have hp : 0 ≤ ∫ x in a..b, momentum q s x := by
    rw [Set.uIcc_of_le hab] at h
    exact integral_nonneg hab fun x hx => momentum_nonneg q hs (h hx)
  exact sub_nonneg.mp (he ▸ hp)

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
