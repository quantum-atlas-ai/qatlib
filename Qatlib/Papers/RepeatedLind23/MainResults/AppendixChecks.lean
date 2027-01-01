/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.ProductInteraction
public import Qatlib.Papers.RepeatedLind23.MainResults.CoherentObstruction

@[expose] public section

/-!
# Limitations of the nonvanishing and saturation assertions in Appendix A

A top-energy eigenprojector commutes with the Hamiltonian. A nonzero
interaction confined to the bath can also have zero reduced dissipator.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Appendix

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath.QubitPauli

/-- The spectral projector at `+1` for the Pauli `Z` Hamiltonian. -/
def topState := Thermal.state 1

theorem top_state : IsDensityOperator topState :=
  Thermal.state_density zero_le_one le_rfl

theorem top_action : pauliZ * topState = topState ∧ topState * pauliZ = topState := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [topState, Thermal.state, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem z_norm : ‖pauliZ‖ = 1 := CStarRing.norm_of_mem_unitary pauliZ_unitary

/-- The input in the saturation sentence after Eq. (A11) yields zero.
An off-diagonal matrix unit does attain the bound. -/
theorem saturation_check :
    topState.traceNorm = 1 ∧
    (commutator pauliZ topState).traceNorm = 0 ∧
    (commutator pauliZ CoherentBath.lowering).traceNorm = 2 * ‖pauliZ‖ ∧
    inducedOneNorm (RIBudgets.commutator pauliZ) = 2 * ‖pauliZ‖ := by
  have ht : topState.traceNorm = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_one]
    exact top_state.1.traceNorm_eq_trace.trans top_state.2
  have hz : (commutator pauliZ topState).traceNorm = 0 := by
    rw [RIBudgets.commutator, top_action.1, top_action.2, sub_self, Matrix.traceNorm_zero]
  have he : (commutator pauliZ CoherentBath.lowering).traceNorm = 2 * ‖pauliZ‖ := by
    rw [RIBudgets.commutator, CoherentBath.lowering_left, CoherentBath.lowering_right,
      sub_neg_eq_add, ← two_smul ℂ, Matrix.traceNorm_smul, CoherentBath.lowering_norm, z_norm]
    norm_num
  have hu (X : Operator 2) (hx : X.traceNorm ≤ 1) :
      (commutator pauliZ X).traceNorm ≤ 2 * ‖pauliZ‖ :=
    (Collision.bracket_le _ _).trans (mul_le_of_le_one_right (by positivity) hx)
  exact ⟨ht,hz,he,le_antisymm (Collision.induced_le hu)
    (he.ge.trans (Collision.le_induced hu CoherentBath.lowering_norm.le))⟩

/-- The infinite-temperature qubit bath of Eq. (33). -/
def hot : Operator 2 := Thermal.state (1 / 2)

theorem hot_density : IsDensityOperator hot :=
  Thermal.state_density (by norm_num) (by norm_num)

theorem hot_scalar : hot = (1 / 2 : ℂ) • (1 : Operator 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [hot, Thermal.state, Matrix.one_apply]

theorem spin_form {D : ℕ} {V : Operator D} (hV : V.IsHermitian) :
    Thermal.interaction V = V ⊗ₖ pauliX := by
  have he : Thermal.lowerᴴ + Thermal.lower = pauliX := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Thermal.lower, pauliX]
  rw [Thermal.interaction, hV.eq, ← Matrix.kronecker_add, he]

/-- The interaction in Eq. (A13) can be nonzero while both the first and
second commutators vanish on every input. -/
theorem zero_commutators (X : Operator 2) :
    let J := Thermal.interaction (1 : Operator 2)
    J ≠ 0 ∧ commutator J (X ⊗ₖ hot) = 0 ∧
    commutator J (commutator J (X ⊗ₖ hot)) = 0 := by
  dsimp only
  rw [spin_form Matrix.isHermitian_one]
  have hJ : (1 : Operator 2) ⊗ₖ pauliX ≠ 0 := by
    intro h
    have e := congrArg (fun A : Thermal.Joint 2 => A (0,0) (0,1)) h
    norm_num [pauliX] at e
  have he : commutator ((1 : Operator 2) ⊗ₖ pauliX) (X ⊗ₖ hot) = 0 := by
    rw [RIBudgets.commutator, hot_scalar, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_one, sub_self]
  rw [he]
  simp [hJ, RIBudgets.commutator]

/-- Eq. (A7) fails under the centering hypothesis alone. -/
theorem mixed_check (X : Operator 2) :
    let U := X ⊗ₖ CoherentBath.bath
    let F := CoherentBath.free
    let J := CoherentBath.coupling
    (commutator F (commutator J U) + commutator J (commutator F U)).traceRight =
      (-2 * Complex.I) • commutator pauliZ X := by
  dsimp only
  have he := CoherentBath.anticommute
  simp only [RIBudgets.commutator, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc,
    Matrix.traceRight_add, Matrix.traceRight_sub, CoherentBath.mixed_left,
    CoherentBath.mixed_right]
  have h₁ := congrArg (fun A : Thermal.Joint 2 => (A * (X ⊗ₖ CoherentBath.bath)).traceRight) he
  have h₂ := congrArg (fun A : Thermal.Joint 2 => ((X ⊗ₖ CoherentBath.bath) * A).traceRight) he
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.traceRight_neg, ← Matrix.mul_assoc] at h₁ h₂
  rw [h₁,h₂]
  module

theorem mixed_nonzero :
    let X := CoherentBath.lowering
    let U := X ⊗ₖ CoherentBath.bath
    let F := CoherentBath.free
    let J := CoherentBath.coupling
    (commutator J U).traceRight = 0 ∧
    (commutator F (commutator J U) + commutator J (commutator F U)).traceRight ≠ 0 := by
  refine ⟨CoherentBath.centred _, ?_⟩
  rw [mixed_check, RIBudgets.commutator, CoherentBath.lowering_left, CoherentBath.lowering_right]
  intro h
  have he := congrArg (fun M : Operator 2 => (M 0 1).im) h
  norm_num [CoherentBath.lowering] at he

end Qatlib.Papers.RepeatedLind23.MainResults.Appendix
