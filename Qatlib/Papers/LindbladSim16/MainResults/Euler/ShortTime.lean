/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Euler.FirstOrder
public import Qatlib.Papers.LindbladSim16.MainResults.Euler.Cancellation

@[expose] public section

/-!
# Short-time estimate with the stated constant

The proof uses the corrected generator and drift formulas. Leading-order
cancellation absorbs the integrated third-order term up to tS = 3/2.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Euler

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open MeasureTheory

variable {D m r : ℕ}

namespace Spec

variable (S : Spec D m)

theorem quadratic_sub (X Y : Joint D r) :
    S.quadratic (X-Y) = S.quadratic X - S.quadratic Y := by
  rw [quadratic,Matrix.mul_sub,Matrix.sub_mul]
  rfl

theorem acceleration_error (X : Joint D r) {t : ℝ} (ht : 0 ≤ t) :
    (tensorLeft S.generator (tensorLeft S.generator (S.trajectory X t)) -
      (S.quadratic X + S.quadratic X)).traceNorm ≤
    (4*S.size^2 - 2*‖S.drift‖^2) * X.traceNorm +
      t * (4*S.size*‖S.drift‖^2 * X.traceNorm) := by
  let Y := S.trajectory X t
  let Z := S.quadratic (Y-X)
  have he (U : Joint D r) :
      U - (S.quadratic X + S.quadratic X) =
        (U - (S.quadratic Y + S.quadratic Y)) + (Z + Z) := by
    unfold Z
    rw [S.quadratic_sub]
    abel
  rw [he]
  have hp : 0 ≤ 4*S.size^2 - 2*‖S.drift‖^2 := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) S.drift_le 2,sq_nonneg S.size]
  have hZ := (S.quadratic_bound (Y-X)).trans (mul_le_mul_of_nonneg_left
    (S.trajectory_change X ht) (sq_nonneg _))
  refine (Matrix.traceNorm_add_le _ _).trans (add_le_add
    ((S.cancellation_bound Y).trans (mul_le_mul_of_nonneg_left (S.trajectory_bound X ht) hp)) ?_)
  exact ((Matrix.traceNorm_add_le Z Z).trans (add_le_add hZ hZ)).trans_eq (by ring)

private theorem absorb {t s u x : ℝ} (hx : 0 ≤ x) (h : t*s ≤ 3/2) :
    t^2/2 * ((4*s^2 - 2*u^2)*x) + t^3/6 * (4*s*u^2*x) ≤ 2*(t*s)^2*x := by
  have ha := mul_le_mul_of_nonneg_right h (show 0 ≤ t^2 * u^2 * x by positivity)
  linarith only [ha]

/-- Direct proof of Eq. (42) for small steps, avoiding Eq. (45). -/
theorem short_error {t : ℝ} (ht : 0 ≤ t) (hs : t*S.size ≤ 3/2) (X : Joint D r) :
    (tensorLeft (S.flow t ht) X - tensorLeft (S.step t) X).traceNorm ≤
      2*(t*S.size)^2 * X.traceNorm := by
  rw [step_reference S ht,← S.trajectory_flow X ht]
  refine (S.trajectory_remainder X (S.quadratic X) (a := (4*S.size^2 -
    2*‖S.drift‖^2)*X.traceNorm) (b := 4*S.size*‖S.drift‖^2 * X.traceNorm) ht
    (fun _ hu => S.acceleration_error X hu)).trans ?_
  exact absorb (Matrix.traceNorm_nonneg X) hs

end Spec

end Qatlib.Papers.LindbladSim16.MainResults.Euler
