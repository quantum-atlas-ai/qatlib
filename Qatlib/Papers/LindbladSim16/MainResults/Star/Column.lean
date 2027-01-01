/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Star.Match

@[expose] public section

/-!
# Column error of a single physical star collision

The cross term multiplies the two independent first-order displacements.
The other contributions are quadratic in the system time and cubic
in its square root, respectively.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Star

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {D m : ℕ} {t : ℝ}

variable (S : Spec D m)

theorem move_energy (ht : 0 ≤ t) : ‖energy S t - 1‖ ≤ root S t ^ 2 :=
  (linear (exponent_skew S.hermitian t)).trans (energy_bound S ht)

theorem move_interaction (ht : 0 ≤ t) : ‖interaction S t - 1‖ ≤ 2*root S t :=
  (linear (exponent_skew (hermitian S) _)).trans (coupling_bound S ht)

theorem energy_remainder (ht : 0 ≤ t) :
    ‖energy S t - (1 + exponent S.ham t)‖ ≤ (root S t ^ 2)^2/2 :=
  (quadratic (exponent_skew S.hermitian t)).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (energy_bound S ht) 2)
      zero_le_two)

theorem interaction_remainder (ht : 0 ≤ t) :
    ‖interaction S t - expansion S t‖ ≤ (2*root S t)^3/6 :=
  (cubic (exponent_skew (hermitian S) _)).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (coupling_bound S ht) 3)
      (by norm_num))

/-- Exact difference before estimating any norms. -/
theorem split (t : ℝ) :
    actual S t - estimate S t =
      system m (energy S t - 1) * (interaction S t - 1) * seed D m +
      seed D m * (energy S t - (1 + exponent S.ham t)) +
      (interaction S t - expansion S t) * seed D m := by
  simp only [actual,estimate,joint,system_sub,system_one,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_one,Matrix.one_mul,Matrix.mul_add,system_seed]
  abel

theorem cross_term (ht : 0 ≤ t) :
    ‖system m (energy S t - 1) * (interaction S t - 1) * seed D m‖ ≤
      root S t ^ 2 * (2*root S t) := by
  refine (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (seed_norm _ _)).trans ?_)
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  exact mul_le_mul ((system_bound _ _).trans (move_energy S ht)) (move_interaction S ht)
    (norm_nonneg _) (sq_nonneg _)

/-- Dimension-free approximation of the initialized column for one
time step, using x = √(t times the operator size). -/
theorem column_error (ht : 0 ≤ t) (hs : t*S.size ≤ 1) :
    ‖actual S t - estimate S t‖ ≤ 4 * root S t ^ 3 := by
  rw [split]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (cross_term S ht) ((Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (seed_norm _ _)).trans (energy_remainder S ht)))))
    ((Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (seed_norm _ _)).trans
        (interaction_remainder S ht)))).trans ?_)
  have hu : root S t ≤ 1 := Real.sqrt_le_one.mpr hs
  have hx := pow_nonneg (root_nonneg S t) 3
  linarith only [hx,mul_le_mul_of_nonneg_left hu hx]

end Qatlib.Papers.LindbladSim16.MainResults.Star
