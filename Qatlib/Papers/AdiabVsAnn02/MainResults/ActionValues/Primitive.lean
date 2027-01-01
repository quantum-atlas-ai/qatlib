/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Wells
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Endpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An elementary primitive on the open barrier
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real

open Triple ActionRate

variable {q : ℕ} {s a b x θ φ : ℝ}

/-- The differentiated phase is regular throughout the open barrier. -/
theorem momentum_deriv (hq : 3 ≤ q) (h : Wells q s θ φ)
    (hx : x ∈ Set.Ioo (weight θ) (weight φ)) :
    HasDerivAt (momentum q s)
      (-(auxiliary q s).quotient (weight θ) (weight φ) x/
        (2*arc x*(auxiliary q s).radius (weight θ) (weight φ) x)) x := by
  have hl := locations h
  have hx' : x ∈ Set.Ioo (0:ℝ) 1 := ⟨hl.1.1.trans hx.1,hx.2.trans hl.2.1.2⟩
  have hp : 0 < arc x := mul_pos hx'.1 (sub_pos.mpr hx'.2)
  have hv := (sqrt_nonneg _).trans (dominates q h.1.2 (Set.Ioo_subset_Icc_self hx'))
  refine (Cubic.phase_deriv hl.2.2 (contact h.1 h.2.2.2.1.scaled)
    (contact h.1 h.2.2.2.2.scaled) (leading hq h.1) (secant_pos hq h) hp hx hv).congr_of_eventuallyEq ?_
  exact Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx') (fun _ hy => physical_phase q h.1.2 hy)

/-- Add the boundary term from integration by parts. -/
def primitiveAt (q : ℕ) (s a b x : ℝ) :=
  (auxiliary q s).endpoint a b x+x*momentum q s x

/-- The expression without the phase term is differentiable right up
to the two endpoints. -/
theorem elementary_deriv (hq : 3 ≤ q) (h : Wells q s θ φ)
    (hx : x < 1) :
    HasDerivAt ((auxiliary q s).endpoint (weight θ) (weight φ))
      ((auxiliary q s).quotient (weight θ) (weight φ) x/
        (2*(1-x)*(auxiliary q s).radius (weight θ) (weight φ) x)) x := by
  have hl := locations h
  exact Cubic.endpoint_deriv hl.2.2 (contact h.1 h.2.2.2.1.scaled)
    (contact h.1 h.2.2.2.2.scaled) hl.2.1.2 (leading hq h.1) (secant_pos hq h)
    ((sqrt_nonneg _).trans (dominates q h.1.2 (Set.right_mem_Icc.mpr zero_le_one))) hx

/-- Cancellation of the phase derivative gives the original integrand. -/
theorem integrated (hq : 3 ≤ q) (h : Wells q s θ φ)
    (hx : x ∈ Set.Ioo (weight θ) (weight φ)) :
    HasDerivAt (primitiveAt q s (weight θ) (weight φ)) (momentum q s x) x := by
  have hl := locations h
  have hx1 := hx.2.trans hl.2.1.2
  have hx0 := hl.1.1.trans hx.1
  have hh := elementary_deriv hq h hx1
  have ht := (hasDerivAt_id' x).mul (momentum_deriv hq h hx)
  convert hh.add ht using 1
  · rfl
  have hr := (Cubic.radius_pos (leading hq h.1) (secant_pos hq h) x).ne'
  have hz := (sub_pos.mpr hx1).ne'
  unfold arc
  field_simp
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
