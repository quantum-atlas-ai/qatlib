/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Shift
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reduction of the limiting coefficients to a single algebraic number
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}
open Coherent Tunneling Matrix
variable {f g c : ℕ → ℝ} {F G : ℕ → ℝ × ℝ} {A B : ℝ × ℝ}
variable {q : Bool} {B₀ E L μ T K R : ℝ}
variable {D : Grid}
variable {l o : ℕ}

/-- A compact algebraic identity for the common critical cotangent. -/
theorem algebraic : rootAtSplit^4+4*rootAtSplit^2 = 1 := by
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul,
    show rootAtSplit^2 = productAtSplit from sq_sqrt product_pos.le,product_identity]

/-- The critical time in normalized cotangent form. -/
theorem split_time : critical = 2/(rootAtSplit+2) := by
  have hp := root_pos
  unfold critical ratioAtSplit
  field_simp

/-- The normalizing length of the two field strengths. -/
theorem split_length : length critical = 1/(rootAtSplit*(rootAtSplit+2)) := by
  have hp := root_pos
  have hh := at_split.1
  rw [first,split_time,div_eq_iff (length_pos _).ne'] at hh
  rw [split_time]
  rw [div_eq_iff (by positivity)] at hh
  field_simp
  linarith only [hh]

/-- The positive radial splitting of the root spin at the critical layer. -/
theorem split_radial : radial critical center = (1+rootAtSplit^2)/(2*(rootAtSplit+2)) := by
  have hp := root_pos
  apply (sq_eq_sq₀ (radial_pos split_in.2 center).le (by positivity)).mp
  rw [radial_sq,split_time,center,home]
  field_simp
  linear_combination -(rootAtSplit^4-4*rootAtSplit^2-1)*algebraic

/-- The factor for the physical layer displacement, squared. -/
theorem split_factor :
    factor center rootAtSplit^2 = (1+rootAtSplit^2)^3/(4*rootAtSplit^2) := by
  have hp := root_pos
  have hd : √center = rootAtSplit*√(1-center) := sub_eq_zero.mp (dev_home hp.le)
  rw [factor,div_pow,← hd,← two_mul,mul_pow,sq_sqrt center_in.1.le,center,home]
  field_simp
  norm_num

/-- The analytic reference coincides with the potential at the split. -/
theorem split_value : valley critical center-bottom critical (reference critical) = 0 := by
  have hu := Set.Ioo_subset_Icc_self center_in
  rw [square_form split_in hu,reduced_split hu,sub_self]
  ring

/-- Exact multiplier of the square at the limiting critical layer. -/
theorem split_multiple :
    multiple critical center = 1/(4*rootAtSplit^2*(rootAtSplit+2)) := by
  have hp := root_pos
  rw [multiple,conjugate,split_value,zero_add,split_radial,at_split.1,at_split.2,split_time]
  field_simp
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
