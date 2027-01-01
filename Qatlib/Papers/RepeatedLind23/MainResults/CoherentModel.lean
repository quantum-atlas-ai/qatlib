/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
public import Qatlib.Foundations.Information.States.PureStateMath.QubitPauli
public import Qatlib.Foundations.Information.States.PureStateMath.PolymorphicPartialTrace

@[expose] public section

/-!
# A centred bath qubit with a nonstationary state

Take one interaction in Definition 1, `H₀ = 0`, `H_E = Z`, `V = Z` and
`ρ_E = (I+Y)/2`. This satisfies Eq. (9) for every system operator. The
state is coherent in the energy basis, outside the thermal specialization.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.CoherentBath

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath.QubitPauli

/-- The raising and lowering convention fixes `a = |0⟩⟨1|`. -/
def lowering : Operator 2 := !![0,1;0,0]

/-- The bath is the positive eigenstate of `Y`. -/
def bath : Operator 2 := (1 / 2 : ℂ) • (1 + pauliY)

/-- The free Hamiltonian with a zero system part. -/
def free : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (1 : Operator 2) ⊗ₖ pauliZ

/-- The interaction at unit strength. -/
def coupling : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pauliZ ⊗ₖ pauliX

/-- Eq. (17) at the coupling `λ = 1 / √τ`. -/
def model (τ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  free + ((Real.sqrt τ : ℂ)⁻¹) • coupling

theorem coupling_form :
    coupling = pauliZᴴ ⊗ₖ lowering + (pauliZᴴ ⊗ₖ lowering)ᴴ := by
  rw [Matrix.kroneckerMap_conjTranspose, QubitPauli.pauliZ_conjTranspose, QubitPauli.pauliZ_conjTranspose,
    ← Matrix.kronecker_add]
  have ha : lowering + loweringᴴ = pauliX := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lowering, pauliX]
  rw [ha]
  rfl

theorem free_hermitian : free.IsHermitian := by
  unfold free Matrix.IsHermitian
  rw [Matrix.kroneckerMap_conjTranspose, Matrix.conjTranspose_one, QubitPauli.pauliZ_conjTranspose]

theorem coupling_hermitian : coupling.IsHermitian := by
  unfold coupling Matrix.IsHermitian
  rw [Matrix.kroneckerMap_conjTranspose, QubitPauli.pauliZ_conjTranspose, QubitPauli.pauliX_conjTranspose]

theorem model_hermitian (τ : ℝ) : (model τ).IsHermitian := by
  unfold model Matrix.IsHermitian
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, free_hermitian.eq,
    coupling_hermitian.eq]
  simp

theorem bath_density : IsDensityOperator bath := by
  have h : bathᴴ * bath = bath := by
    unfold bath
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      pauliY_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_add, Matrix.mul_one, pauliY_sq]
    simp only [star_div₀, star_one, star_ofNat, smul_smul]
    module
  refine ⟨h ▸ Matrix.posSemidef_conjTranspose_mul_self bath, ?_⟩
  simp [bath]

theorem nonstationary : pauliZ * bath ≠ bath * pauliZ := by
  intro h
  have e := congrArg (fun A : Operator 2 => A 0 1) h
  have e' := congrArg Complex.im e
  norm_num [bath, pauliZ, pauliY, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at e'

theorem x_average : (pauliX * bath).trace = 0 := by
  simp [bath, Matrix.mul_add, Matrix.trace_add]
  norm_num [pauliX, pauliY, Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two]

/-- A bridge from the public polymorphic partial trace to the source interface. -/
theorem discard_tensor {d e : ℕ} (A : Operator d) (B : Operator e) :
    (A ⊗ₖ B).traceRight = B.trace • A :=
  PolymorphicPartialTrace.partialTraceRight_kronecker A B

theorem centred (X : Operator 2) :
    (commutator coupling (X ⊗ₖ bath)).traceRight = 0 := by
  rw [RIBudgets.commutator, coupling, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.traceRight_sub, discard_tensor, discard_tensor, Matrix.trace_mul_comm bath,
    x_average, zero_smul, zero_smul, sub_zero]

theorem coupling_sq : coupling * coupling = 1 := by
  rw [coupling, ← Matrix.mul_kronecker_mul, pauliZ_sq, pauliX_sq, Matrix.one_kronecker_one]

/-- The double commutator of Eq. (15) is a dephasing generator. -/
theorem double_bracket (X : Operator 2) :
    (commutator coupling (commutator coupling (X ⊗ₖ bath))).traceRight =
      (2 : ℂ) • (X - pauliZ * X * pauliZ) := by
  have hc : (coupling * (X ⊗ₖ bath) * coupling).traceRight = pauliZ * X * pauliZ := by
    rw [coupling, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, discard_tensor,
      Matrix.trace_mul_comm _ pauliX, ← Matrix.mul_assoc, pauliX_sq, Matrix.one_mul,
      bath_density.2, one_smul]
  rw [RIBudgets.commutator, RIBudgets.commutator, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc coupling _ coupling, Matrix.mul_assoc _ coupling coupling,
    coupling_sq, Matrix.one_mul, Matrix.mul_one, Matrix.traceRight_sub, Matrix.traceRight_sub,
    Matrix.traceRight_sub, hc, discard_tensor, bath_density.2, one_smul]
  module

end Qatlib.Papers.RepeatedLind23.MainResults.CoherentBath
