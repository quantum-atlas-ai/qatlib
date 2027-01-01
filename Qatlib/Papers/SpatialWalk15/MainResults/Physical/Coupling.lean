/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Correction
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact identities behind the approximate two-state dynamics

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V]
variable {H A B : Matrix V V ℂ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d r t ε σ δ η : ℝ}


/-- Action in the frame of the free principal energy. -/
theorem subtract_top (H : Matrix V V ℂ) (w x : EuclideanSpace ℂ V) (a : ℝ) :
    op (plusOracle H a w) x - (a:ℂ) • x = ⟪w,x⟫_ℂ • w - (a:ℂ) • loss H x := by
  rw [apply_plus,loss]
  module

/-- The corrected input sees the target direction, with quadratic
error coming only from the small initial target component. -/
theorem Corrects.forward (h : Prepared H s w z c ε) (hy : Corrects H s w z y c ε) :
    op (plusOracle H (calibration H z ε) w) (s+y) - (calibration H z ε:ℂ) • (s+y) =
      ((ε*amplitude H z:ℝ):ℂ) • direction z + (ε:ℂ)^2 • s := by
  have hs : ⟪w,s⟫_ℂ = (ε:ℂ) := by rw [← inner_conj_symm,h.overlap,Complex.conj_ofReal]
  have he : loss H (s+y) = loss H y := by rw [loss,loss,map_add,h.gap.top,add_sub_add_left_eq_sub]
  rw [subtract_top,inner_add_right,hs,hy.1,add_zero,he,hy.2.1,adjustment,rest,Complex.ofReal_mul]
  module

/-- The coupling and the shift obey an exact vector identity. -/
theorem Prepared.target_identity (h : Prepared H s w z c ε) :
    (amplitude H z:ℂ) • w = ((ε*amplitude H z:ℝ):ℂ) • s +
      (calibration H z ε:ℂ) • ((1:ℂ)-(ε:ℂ)^2) • loss H (direction z) := by
  rw [← mul_smul (calibration H z ε:ℂ),← Complex.ofReal_pow,← Complex.ofReal_one,
    ← Complex.ofReal_sub,← Complex.ofReal_mul,h.calibration_eq,h.direction_eq,rest,
    amplitude,Complex.ofReal_mul,Complex.ofReal_div,div_eq_mul_inv]
  module

/-- The reverse equation includes the correction to the input
and the finite-size normalization of the calibration. -/
theorem Prepared.backward (h : Prepared H s w z c ε) (y : EuclideanSpace ℂ V) :
    op (plusOracle H (calibration H z ε) w) (direction z) -
        (calibration H z ε:ℂ) • direction z -
        ((ε*amplitude H z:ℝ):ℂ) • (s+y) =
      -(((ε*amplitude H z:ℝ):ℂ) • y +
        ((calibration H z ε*ε^2:ℝ):ℂ) • loss H (direction z)) := by
  rw [subtract_top,h.direction_target,h.target_identity,Complex.ofReal_mul,
    Complex.ofReal_mul,Complex.ofReal_pow]
  module

/-- A uniform scalar bound for the reverse equation. -/
theorem Corrects.residual (h : Prepared H s w z c ε) (hy : Corrects H s w z y c ε) :
    ‖op (plusOracle H (calibration H z ε) w) (direction z) -
        (calibration H z ε:ℂ) • direction z -
        ((ε*amplitude H z:ℝ):ℂ) • (s+y)‖ ≤ 6*ε^2/(1-c) := by
  have hp := h.small.1
  have hn := sub_pos.mpr h.gap.bounds.2
  have ha : 0 < calibration H z ε := by linarith [h.half]
  rw [h.backward,norm_neg]
  apply (norm_add_le _ _).trans
  rw [scale_norm,scale_norm,abs_of_pos (mul_pos hp h.amp_pos),
    abs_of_pos (mul_pos ha (pow_pos hp _))]
  have hu := mul_le_of_le_one_right hp.le h.amp_le
  refine (add_le_add (mul_le_mul hu hy.2.2 (norm_nonneg _) hp.le)
    (mul_le_mul (mul_le_mul_of_nonneg_right h.interval.2 (sq_nonneg _))
      h.direction_cost (norm_nonneg _) (by positivity))).trans_eq ?_
  ring

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
