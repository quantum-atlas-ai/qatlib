/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.FlatGap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sharpness of the path lower bound up to the factor pi squared

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {n : ℕ}

namespace Cosine

open Real

open scoped Topology

/-- Ratio between the exact flat gap and the canonical-path bound, indexed from
the two-site chain so that there is always a second eigenvalue. -/
def comparison (k : ℕ) :=
  separation (SimpleGraph.pathGraph (k+2)) 0 / (1/(((k:ℝ)+2)*((k:ℝ)+1)))

/-- Separate the removable trigonometric singularity from the finite length correction. -/
theorem ratio (k : ℕ) :
    comparison k =
      π^2*(sin (π/(2*((k:ℝ)+2)))/(π/(2*((k:ℝ)+2))))^2*(1-1/((k:ℝ)+2)) := by
  rw [comparison,flat_gap]
  push_cast
  field_simp [pi_ne_zero]
  ring

/-- At fixed potential zero, the gap divided by the right side of (72) tends to π². -/
theorem tight : Tendsto comparison atTop (𝓝 (π^2)) := by
  let x : ℕ → ℝ := fun k => π/(2*((k:ℝ)+2))
  have ht : Tendsto (fun k : ℕ => (k:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun k => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have h : Tendsto x atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(ht.const_mul_atTop (by norm_num : (0:ℝ)<2)).const_div_atTop π,?_⟩
    exact Eventually.of_forall fun k => show x k ≠ 0 from (by unfold x; positivity)
  have hr : Tendsto (fun k => sin (x k) / x k) atTop (𝓝 1) :=
    tendsto_sin_div_nhdsNE_zero.comp h
  have ha := ((hr.pow 2).const_mul (π^2)).mul
    (tendsto_const_nhds (x := (1:ℝ)) |>.sub (ht.const_div_atTop 1))
  simp only [one_pow,mul_one,sub_zero] at ha
  exact ha.congr (fun k => (ratio k).symm)

end Cosine

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
