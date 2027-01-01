/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Limit
public import Qatlib.Foundations.Operator.Matrices.MatrixAlgebra.ParamWord.ExponentialLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Matrix actions on the exact unsegmented input trajectory
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]


/-- The state space with the physical Euclidean norm of Eq. (2). -/
abbrev Space (I : Type) := EuclideanSpace ℂ I

/-- Taking a matrix on a fixed state is a continuous real linear map. -/
def onState (v : Space I) : Matrix I I ℂ →L[ℝ] Space I :=
  Qatlib.Foundations.MatrixAlgebra.ParamWord.matrixStateCLM v

/-- Matrix evaluation at the given physical vector. -/
theorem onState_eq (v : Space I) (A : Matrix I I ℂ) : onState v A = (toEuclideanCLM (𝕜:=ℂ) (n:=I)) A v := rfl

/-- Matrix multiplication acts in the same order as the original word. -/
theorem onState_mul (v : Space I) (A B : Matrix I I ℂ) :
    onState v (A*B) = onState (onState v B) A := by
  simp only [onState_eq,map_mul]
  rfl

/-- The zero-time matrix preserves every input vector. -/
theorem onState_one (v : Space I) : onState v 1 = v := by
  rw [onState_eq,map_one]
  rfl

/-- Evaluation at a fixed vector is bounded by the induced operator norm. -/
theorem norm_state (v : Space I) (A : Matrix I I ℂ) :
    ‖onState v A‖ ≤ ‖A‖ * ‖v‖ := by
  exact ((toEuclideanCLM (𝕜:=ℂ) (n:=I)) A).le_opNorm v

/-- Left multiplication by a unitary cannot increase state error. -/
theorem contract (v : Space I) {A : Matrix I I ℂ} (ha : A ∈ Matrix.unitaryGroup I ℂ) :
    ‖onState v A‖ ≤ ‖v‖ :=
  (norm_state v A).trans (mul_le_of_le_one_left (norm_nonneg _)
    (Qatlib.Foundations.OperatorErrors.OperatorError.l2_norm_unitary_le_one ha))

/-- Exact trajectory used in every time-dependent nested commutator.
The time parameter is the physical time, including on shifted segments. -/
def orbit (H : Matrix I I ℂ) (v : Space I) (s : ℝ) :=
  onState v (NormedSpace.exp (s • H))

/-- Time zero gives the specified input exactly. -/
theorem orbit_zero (H : Matrix I I ℂ) (v : Space I) : orbit H v 0 = v := by
  rw [orbit,zero_smul,NormedSpace.exp_zero,onState_one]

/-- Semigroup relation for the exact trajectory. -/
theorem orbit_add (H : Matrix I I ℂ) (v : Space I) (a s : ℝ) :
    orbit H (orbit H v a) s = orbit H v (a+s) := by
  have he : Commute (s • H) (a • H) := ((Commute.refl H).smul_left s).smul_right a
  rw [orbit,orbit,← onState_mul,← Matrix.exp_add_of_commute _ _ he,← add_smul,
    add_comm,orbit]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
