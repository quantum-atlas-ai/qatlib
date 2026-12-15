/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QuantumInfo.Channels.CPTP
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
public import Qatlib.Foundations.Operator.Norms.OperatorErrors.OperatorError
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
import Qatlib.Concepts.Information.Channels.RawChannelWord.CptpWordBound.RawChannelWord
import Qatlib.Concepts.Dynamics.Products.TrotterFormula.LieStrang.HermitianEvolutionStability
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Simulation by finite unitary dilations

A finite dissipative channel can be realized by attaching a fixed auxiliary state,
conjugating by a joint unitary, and discarding registers. The construction and its
operator and trace norm stability are a channel implementation alongside the observable
reconstruction discussed in [DiCandiaEtAl2015]. The stability bound is linear in
the operator error of the implemented joint unitary.

[Scientific Reports article](https://doi.org/10.1038/srep09981)
-/

namespace Qatlib.Papers.Dissipative15.Dilation

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.RawChannelWord.CptpWordBound
open Qatlib.Concepts.TrotterFormula.LieStrang

variable {I A O : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype O]

/-- Append a fixed auxiliary density state by a Kronecker product. -/
noncomputable def appendState (σ : MState A) : CPTPMap I (I × A) ℂ where
  toLinearMap := {
    toFun := fun X => Matrix.kroneckerMap (· * ·) X σ.m
    map_add' := by simp [Matrix.add_kronecker]
    map_smul' := by simp [Matrix.smul_kronecker]
  }
  cp := MatrixMap.kron_kronecker_const σ.psd
  TP := by intro X; simp [Matrix.trace_kronecker]

/-- Preparing the auxiliary register multiplies each system matrix entry by its
corresponding auxiliary entry. -/
theorem append_state_entry (σ : MState A) (X : Matrix I I ℂ) (i j : I) (a b : A) :
    (appendState σ).map X (i, a) (j, b) = X i j * σ.m a b := rfl

/-- The channel obtained from an auxiliary state, a joint unitary, and a fixed reduction. -/
noncomputable def reducedUnitary (σ : MState A) (R : CPTPMap (I × A) O ℂ)
    (U : Matrix.unitaryGroup (I × A) ℂ) : CPTPMap I O ℂ :=
  R.compose ((CPTPMap.ofUnitary U).compose (appendState σ))

/-- The reduced channel conjugates the prepared matrix and then applies the reduction. -/
theorem reduced_unitary_apply (σ : MState A) (R : CPTPMap (I × A) O ℂ)
    (U : Matrix.unitaryGroup (I × A) ℂ) (X : Matrix I I ℂ) :
    (reducedUnitary σ R U).map X = R.map (U.val * (appendState σ).map X * U.valᴴ) := rfl

/-- Evolve the system with an auxiliary state and trace out the auxiliary register. -/
noncomputable def ancillaChannel (σ : MState A) (U : Matrix.unitaryGroup (I × A) ℂ) :
    CPTPMap I I ℂ :=
  reducedUnitary σ CPTPMap.traceRight U

/-- The explicit partial trace formula holds on every input matrix. -/
theorem ancilla_channel_apply (σ : MState A) (U : Matrix.unitaryGroup (I × A) ℂ)
    (X : Matrix I I ℂ) :
    (ancillaChannel σ U).map X =
      Matrix.traceRight (U.val * (appendState σ).map X * U.valᴴ) := rfl

/-- Attaching a state, unitary evolution, and partial trace produce a completely
positive trace-preserving map. -/
theorem ancilla_channel_cptp (σ : MState A) (U : Matrix.unitaryGroup (I × A) ℂ) :
    (ancillaChannel σ U).map.IsCompletelyPositive ∧
      (ancillaChannel σ U).map.IsTracePreserving :=
  ⟨(ancillaChannel σ U).cp, (ancillaChannel σ U).TP⟩

/-- Changing a unitary to a nearby unitary changes the trace norm of its conjugation
output by at most twice the operator discrepancy times the input trace norm. -/
private theorem unitary_conjugation_error {J : Type} [Fintype J] [DecidableEq J]
    (U V : Matrix.unitaryGroup J ℂ) (X : Matrix J J ℂ) :
    (U.val * X * U.valᴴ - V.val * X * V.valᴴ).traceNorm ≤
      2 * ‖U.val - V.val‖ * X.traceNorm := by
  have hX := Matrix.traceNorm_nonneg X
  have hU := l2_norm_unitary_le_one U.property
  have hV : ‖V.valᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact l2_norm_unitary_le_one V.property
  have hsplit : U.val * X * U.valᴴ - V.val * X * V.valᴴ =
      U.val * X * (U.valᴴ - V.valᴴ) + (U.val - V.val) * X * V.valᴴ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [hsplit]
  calc
    _ ≤ (U.val * X * (U.valᴴ - V.valᴴ)).traceNorm +
        ((U.val - V.val) * X * V.valᴴ).traceNorm :=
      Matrix.traceNorm_add_le _ _
    _ ≤ (U.val * X).traceNorm * ‖U.valᴴ - V.valᴴ‖ +
        ((U.val - V.val) * X).traceNorm * ‖V.valᴴ‖ :=
      add_le_add (Matrix.traceNorm_mul_le_traceNorm_opNorm _ _)
        (Matrix.traceNorm_mul_le_traceNorm_opNorm _ _)
    _ ≤ (‖U.val‖ * X.traceNorm) * ‖U.valᴴ - V.valᴴ‖ +
        (‖U.val - V.val‖ * X.traceNorm) * ‖V.valᴴ‖ := by
      gcongr <;> exact Matrix.traceNorm_mul_le_opNorm_traceNorm _ _
    _ ≤ (1 * X.traceNorm) * ‖U.val - V.val‖ +
        (‖U.val - V.val‖ * X.traceNorm) * 1 := by
      rw [← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]
      gcongr
    _ = _ := by ring

variable [DecidableEq O]

/-- Attachment and reduction are trace-norm contractions, so their use costs no
dimension-dependent factor in the physical simulation error. -/
theorem reduced_unitary_trace_error (σ : MState A) (R : CPTPMap (I × A) O ℂ)
    (U V : Matrix.unitaryGroup (I × A) ℂ) (X : Matrix I I ℂ) :
    ((reducedUnitary σ R U).map X - (reducedUnitary σ R V).map X).traceNorm ≤
      2 * ‖U.val - V.val‖ * X.traceNorm := by
  let Y := (appendState σ).map X
  rw [reduced_unitary_apply, reduced_unitary_apply, ← map_sub]
  refine (cp_tp_raw_contraction R.map R.cp R.TP _).trans
    ((unitary_conjugation_error U V Y).trans ?_)
  exact mul_le_mul_of_nonneg_left
    (cp_tp_raw_contraction (appendState σ).map (appendState σ).cp (appendState σ).TP X)
    (mul_nonneg (by norm_num) (norm_nonneg _))

set_option maxHeartbeats 1200000 in
/-- The operator norm is at most the trace norm, by singular value decomposition. -/
theorem operator_norm_le_trace_norm {J : Type} [Fintype J] [DecidableEq J]
    (X : Matrix J J ℂ) : ‖X‖ ≤ X.traceNorm := by
  obtain ⟨U, V, h⟩ := Matrix.exists_svd_sqrt_eigenvalues X
  let hH : (Xᴴ * X).IsHermitian := by
    simpa using Matrix.isHermitian_mul_conjTranspose_self X.conjTranspose
  let s : J → ℂ := fun i => singularValues X i
  have eigen_eq {B C : Matrix J J ℂ} (hB : B.IsHermitian) (hC : C.IsHermitian)
      (he : B = C) : hB.eigenvalues = hC.eigenvalues := by
    subst C
    rfl
  have hs : (fun i : J => (Real.sqrt (hH.eigenvalues i) : ℂ)) = s := by
    have he := eigen_eq (Matrix.isHermitian_mul_conjTranspose_self X.conjTranspose) hH
      (by rw [Matrix.conjTranspose_conjTranspose])
    funext i
    change (↑(Real.sqrt (hH.eigenvalues i)) : ℂ) =
      ↑(Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self X.conjTranspose).eigenvalues i))
    rw [he]
  change X = U.val * Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)) * V.valᴴ at h
  rw [hs] at h
  have hu := l2_norm_unitary_le_one U.property
  have hv : ‖V.valᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact l2_norm_unitary_le_one V.property
  calc
    ‖X‖ = ‖U.val * Matrix.diagonal s * V.valᴴ‖ :=
      congrArg (fun A : Matrix J J ℂ => ‖A‖) h
    _ ≤ (‖U.val‖ * ‖Matrix.diagonal s‖) * ‖V.valᴴ‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (1 * ‖Matrix.diagonal s‖) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hu (norm_nonneg (Matrix.diagonal s)))
        hv (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg (Matrix.diagonal s)))
    _ = ‖Matrix.diagonal s‖ := by rw [one_mul, mul_one]
    _ ≤ X.traceNorm := by
      rw [Matrix.l2_opNorm_diagonal, Matrix.traceNorm_eq_sum_singularValues]
      apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ =>
        singularValues_nonneg X i)).2
      intro i
      rw [show s i = (singularValues X i : ℂ) from rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (singularValues_nonneg X i)]
      exact Finset.single_le_sum (fun j _ => singularValues_nonneg X j) (Finset.mem_univ i)

/-- The same simulation bound controls the operator norm of the reduced outputs. -/
theorem reduced_unitary_operator_error (σ : MState A) (R : CPTPMap (I × A) O ℂ)
    (U V : Matrix.unitaryGroup (I × A) ℂ) (X : Matrix I I ℂ) :
    ‖(reducedUnitary σ R U).map X - (reducedUnitary σ R V).map X‖ ≤
      2 * ‖U.val - V.val‖ * X.traceNorm :=
  (operator_norm_le_trace_norm _).trans (reduced_unitary_trace_error σ R U V X)

/-- If the implemented and ideal joint Hamiltonians are Hermitian, the reduced
channel trace error is bounded by their operator discrepancy times twice the time. -/
theorem reduced_hamiltonian_trace_error (σ : MState A) (R : CPTPMap (I × A) O ℂ)
    (H G : Matrix (I × A) (I × A) ℂ) (hH : H.IsHermitian) (hG : G.IsHermitian)
    (t : ℝ) (X : Matrix I I ℂ) :
    Matrix.traceNorm
      ((reducedUnitary σ R ⟨HamiltonianEvolution H t, hamiltonianEvolution_unitary hH t⟩).map X -
        (reducedUnitary σ R ⟨HamiltonianEvolution G t, hamiltonianEvolution_unitary hG t⟩).map X) ≤
      2 * |t| * ‖H - G‖ * X.traceNorm := by
  refine (reduced_unitary_trace_error σ R _ _ X).trans ?_
  have h := hermitian_evolution_noncommuting_stability_fintype H G t hH hG
  calc
    _ ≤ (2 * (|t| * ‖H - G‖)) * X.traceNorm :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num))
        (Matrix.traceNorm_nonneg X)
    _ = _ := by ring

omit [Fintype A] [DecidableEq A] in
/-- Every finite target channel admits this simulation with an exact unitary and two
auxiliary registers of the output dimension. -/
theorem target_has_unitary_simulation [Inhabited O] (T : CPTPMap I O ℂ) :
    let σ := MState.pure (_root_.Ket.basis (default : O × O))
    let R : CPTPMap (I × (O × O)) O ℂ :=
      CPTPMap.traceLeft.compose CPTPMap.traceLeft
    ∃ U : Matrix.unitaryGroup (I × (O × O)) ℂ, T = reducedUnitary σ R U := by
  dsimp only
  obtain ⟨U, hU⟩ := T.purify_IsUnitary
  refine ⟨U, ?_⟩
  let σ := MState.pure (_root_.Ket.basis (default : O × O))
  let prep : CPTPMap I (I × (O × O)) ℂ :=
    (CPTPMap.id.prod (CPTPMap.replacement σ)).compose
      (CPTPMap.ofEquiv (Equiv.prodPUnit I).symm)
  have hp : prep = appendState σ := by
    apply CPTPMap.ext
    ext X ⟨i, a⟩ ⟨j, b⟩
    simpa only [prep, σ, append_state_entry] using CPTPMap.prep_append_map_entry X i a j b
  rw [T.purify_trace, hU]
  change (((CPTPMap.traceLeft.compose CPTPMap.traceLeft).compose
    (CPTPMap.ofUnitary U)).compose (CPTPMap.id.prod (CPTPMap.replacement σ))).compose _ = _
  rw [CPTPMap.compose_assoc]
  simp only [prep] at hp
  rw [hp]
  exact CPTPMap.compose_assoc _ _ _

omit [Fintype A] [DecidableEq A] in
/-- An arbitrary target has an ideal dilation whose approximation error controls
both the trace and operator norm errors of the implemented channel. -/
theorem target_simulation_error [Inhabited O] (T : CPTPMap I O ℂ) :
    let σ := MState.pure (_root_.Ket.basis (default : O × O))
    let R : CPTPMap (I × (O × O)) O ℂ := CPTPMap.traceLeft.compose CPTPMap.traceLeft
    ∃ U : Matrix.unitaryGroup (I × (O × O)) ℂ,
      ∀ (V : Matrix.unitaryGroup (I × (O × O)) ℂ) (X : Matrix I I ℂ),
        ((reducedUnitary σ R V).map X - T.map X).traceNorm ≤
          2 * ‖V.val - U.val‖ * X.traceNorm ∧
        ‖(reducedUnitary σ R V).map X - T.map X‖ ≤ 2 * ‖V.val - U.val‖ * X.traceNorm := by
  dsimp only
  obtain ⟨U, hU⟩ := target_has_unitary_simulation T
  refine ⟨U, fun V X => ?_⟩
  rw [hU]
  exact ⟨reduced_unitary_trace_error _ _ V U X, reduced_unitary_operator_error _ _ V U X⟩

end Qatlib.Papers.Dissipative15.Dilation
