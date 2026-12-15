/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BQPvsPHRaz18.OracleSep.ScoreExpectations
public import Qatlib.Papers.QAlgorithms97.MainResults.OracleInterfaces
public import Qatlib.Foundations.Operator.Matrices.MatrixGeometry.BranchUnitary.Defs

@[expose] public section

/-!
# One-query Forrelation readout

The two halves of a sign table share an XOR query address with a Boolean
branch bit. A clean minus target converts the query to phases on both branches.
A controlled register Hadamard and a Hadamard on the branch bit yield the
acceptance probability in Section 6 of the Raz–Tal report. The word uses
full-register gates at the layer granularity.
-/

noncomputable section
namespace Qatlib.Papers.BQPvsPHRaz18.OracleSep

open MeasureTheory
open scoped BigOperators Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Papers.BQPvsPHRaz18.OracleSep.SourceModel
open Qatlib.Papers.QAlgorithms97.MainResults.OracleInterfaces
open Qatlib.Foundations.MatrixGeometry.BranchUnitary

/-- A Boolean branch bit selects the left or right half of the sign table. -/
def sourceQueryTable {n : ℕ} (z : PIdx n → Bool) (p : Idx n × Bool) : Bool :=
  if p.2 then z (Sum.inr p.1) else z (Sum.inl p.1)

/-- Apply the register Hadamard on the right branch and the identity on the left. -/
def sourceControlledWalsh (n : ℕ) : Matrix (Idx n × Bool) (Idx n × Bool) ℂ :=
  controlled (fun c : Bool => if c then HadamardN n else 1)

/-- The query word on the address and branch registers before adjoining the answer bit. -/
def sourcePhaseWord (n : ℕ) : Circuit (Idx n × Bool) :=
  [.gate (TensorGate (HadamardN n) Hadamard), .query,
    .gate (sourceControlledWalsh n),
    .gate (TensorGate (1 : Matrix (Idx n) (Idx n) ℂ) Hadamard)]

/-- The physical XOR-query word, including the answer bit. -/
def sourceXorWord (n : ℕ) : Circuit ((Idx n × Bool) × Bool) :=
  LiftCircuit (sourcePhaseWord n)

/-- The input has a zero address and branch, with a minus state in the oracle target. -/
def sourceXorInput (n : ℕ) : QState ((Idx n × Bool) × Bool) :=
  TensorState (TensorState (Ket (ZeroStr n)) (Ket false)) Minus

/-- The source readout accepts on branch zero, summing over address and answer outcomes. -/
def sourceAcceptProb {n : ℕ} (z : PIdx n → Bool) : ℝ :=
  MeasureProb (Run (BitOracleOn (sourceQueryTable z)) (sourceXorWord n) (sourceXorInput n))
    ((Finset.univ ×ˢ ({false} : Finset Bool)) ×ˢ (Finset.univ : Finset Bool))

/-- The branch-selective Walsh gate is unitary. -/
theorem source_controlled_walsh_unitary (n : ℕ) :
    sourceControlledWalsh n ∈ Matrix.unitaryGroup (Idx n × Bool) ℂ := by
  apply controlled_unitary
  intro c
  cases c
  · exact Submonoid.one_mem _
  · exact hadamardN_unitary n

/-- All explicit gates in the phase word are unitary. -/
theorem source_phase_word_unitary (n : ℕ) : IsUnitaryCircuit (sourcePhaseWord n) := by
  simp only [sourcePhaseWord, isUnitaryCircuit_gate, isUnitaryCircuit_query, isUnitaryCircuit_nil,
    and_true]
  exact ⟨tensorGate_unitary (hadamardN_unitary n) hadamard_unitary,
    source_controlled_walsh_unitary n, tensorGate_unitary (Submonoid.one_mem _) hadamard_unitary⟩

/-- The XOR word has unitary gates and uses exactly one query to the combined table. -/
theorem source_xor_word_one_query (n : ℕ) :
    IsUnitaryCircuit (sourceXorWord n) ∧ QueryCount (sourceXorWord n) = 1 := by
  refine ⟨(source_phase_word_unitary n).lift, ?_⟩
  simp [sourceXorWord, sourcePhaseWord]

/-- At full-register granularity, the XOR word has three explicit matrix-gate layers. -/
theorem source_xor_layer_count (n : ℕ) : GateCount (sourceXorWord n) = 3 := by
  simp [sourceXorWord, sourcePhaseWord]

/-- The fixed input to the XOR word is normalized. -/
theorem source_xor_input_normalized (n : ℕ) : Normalized (sourceXorInput n) :=
  normalized_tensorState (normalized_tensorState (normalized_ket _) (normalized_ket _))
    normalized_minus

/-- The answer qubit is restored to the minus state after physical execution. -/
theorem source_xor_run (n : ℕ) (z : PIdx n → Bool) :
    Run (BitOracleOn (sourceQueryTable z)) (sourceXorWord n) (sourceXorInput n) =
      TensorState
        (Run (PhaseOracle (sourceQueryTable z)) (sourcePhaseWord n)
          (TensorState (Ket (ZeroStr n)) (Ket false))) Minus := by
  simp only [sourceXorWord, sourceXorInput, sourcePhaseWord, liftCircuit_gate, liftCircuit_query,
    liftCircuit_nil, run_gate, run_query, run_nil, applyGate_liftGate, bitOracle_minus]

/-- The real indicator sign agrees with the complex phase used by the XOR oracle. -/
private theorem source_sign_cast (b : Bool) :
    (↑(signVal b) : ℂ) = (if b then (-1 : ℂ) else 1) := by
  cases b <;> simp [signVal]

/-- Reading branch zero after the control Hadamard adds the two preceding amplitudes. -/
private theorem source_control_hadamard_zero {n : ℕ} (ψ : QState (Idx n × Bool)) (i : Idx n) :
    ApplyGate (TensorGate (1 : Matrix (Idx n) (Idx n) ℂ) Hadamard) ψ (i, false) =
      (Real.sqrt 2 : ℂ)⁻¹ * (ψ (i, false) + ψ (i, true)) := by
  simp only [ApplyGate, Matrix.mulVec, dotProduct, TensorGate, Matrix.kronecker_apply,
    Fintype.sum_prod_type, Fintype.sum_bool, hadamard_false_apply, Matrix.one_apply]
  simp [ite_mul, mul_add, mul_comm, Finset.sum_add_distrib, add_comm]

/-- The two unnormalized real branch vectors just before the final control Hadamard. -/
private def sourceBranch {n : ℕ} (z : PIdx n → Bool) (c : Bool) : Idx n → ℝ :=
  if c then sourceWalsh n *ᵥ (fun j => signVal (z (Sum.inr j)))
  else fun i => signVal (z (Sum.inl i))

/-- The phase query on the prepared state produces the signed uniform amplitudes. -/
private theorem source_phase_amplitude {n : ℕ} (z : PIdx n → Bool) (i : Idx n) (c : Bool) :
    ApplyGate (PhaseOracle (sourceQueryTable z)) (TensorState (Uniform (Idx n)) Plus) (i, c) =
      (↑(((Real.sqrt (N n : ℝ))⁻¹ * (Real.sqrt 2)⁻¹) *
        signVal (sourceQueryTable z (i, c))) : ℂ) := by
  simp only [phaseOracle_apply, ← source_sign_cast, tensorState_apply, Uniform, card_idx,
    Plus, hadamard_apply_false, Complex.ofReal_mul, Complex.ofReal_inv]
  ring

/-- The coherent Walsh gate produces the normalized left signs and the normalized right transform. -/
private theorem source_branch_amplitude {n : ℕ} (z : PIdx n → Bool) (i : Idx n) (c : Bool) :
    ApplyGate (sourceControlledWalsh n)
      (ApplyGate (PhaseOracle (sourceQueryTable z)) (TensorState (Uniform (Idx n)) Plus)) (i, c) =
        (↑(((Real.sqrt (N n : ℝ))⁻¹ * (Real.sqrt 2)⁻¹) * sourceBranch z c i) : ℂ) := by
  change (controlled (fun c : Bool => if c then HadamardN n else 1) *ᵥ
    ApplyGate (PhaseOracle (sourceQueryTable z)) (TensorState (Uniform (Idx n)) Plus)) (i,c) = _
  rw [controlled_apply]
  cases c
  · simp [sourceBranch, source_phase_amplitude, sourceQueryTable]
  · simp only [↓reduceIte, sourceBranch, source_phase_amplitude, sourceQueryTable,
      Matrix.mulVec, dotProduct, sourceWalsh, Complex.ofReal_mul, Complex.ofReal_sum,
      ← had_entry_complex]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- The branch-zero output is the real sum of the two branch vectors with the Hadamard scaling. -/
private theorem source_zero_amplitude {n : ℕ} (z : PIdx n → Bool) (i : Idx n) :
    Run (PhaseOracle (sourceQueryTable z)) (sourcePhaseWord n)
      (TensorState (Ket (ZeroStr n)) (Ket false)) (i,false) =
      (↑((Real.sqrt (N n : ℝ))⁻¹ * (sourceBranch z false i + sourceBranch z true i) / 2) : ℂ) := by
  simp only [sourcePhaseWord, run_gate, run_query, run_nil, applyGate_tensorGate,
    applyGate_hadamardN_ket_zero, applyGate_hadamard_ket_false, source_control_hadamard_zero,
    source_branch_amplitude, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_inv,
    Complex.ofReal_div, Complex.ofReal_ofNat]
  have h : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by rw [inv_pow, sqrt2_sq]
  linear_combination ((Real.sqrt (N n : ℝ) : ℂ)⁻¹ *
    (↑(sourceBranch z false i) + ↑(sourceBranch z true i))) * h

/-- Each unnormalized real branch has squared length equal to the address-space size. -/
private theorem source_branch_mass {n : ℕ} (z : PIdx n → Bool) (c : Bool) :
    (∑ i, sourceBranch z c i ^ 2) = (N n : ℝ) := by
  have hs (b : Bool) : signVal b ^ 2 = 1 := by cases b <;> norm_num [signVal]
  cases c
  · simp only [sourceBranch, Bool.false_eq_true, ↓reduceIte, hs,
      Finset.sum_const, Finset.card_univ, card_idx, nsmul_eq_mul, mul_one]
  · simp only [sourceBranch, ↓reduceIte]
    rw [orthogonal_square_sum _ (source_walsh_gram n)]
    simp only [hs, Finset.sum_const, Finset.card_univ, card_idx, nsmul_eq_mul, mul_one]

/-- The overlap of the unnormalized branches is the source score times the address-space size. -/
private theorem source_branch_overlap {n : ℕ} (z : PIdx n → Bool) :
    (∑ i, sourceBranch z false i * sourceBranch z true i) =
      (N n : ℝ) * scoreSigns (fun i => z (Sum.inl i)) (fun j => z (Sum.inr j)) := by
  have hN : (N n : ℝ) ≠ 0 := by unfold N; positivity
  simp only [sourceBranch, Bool.false_eq_true, ↓reduceIte, sourceWalsh,
    Matrix.mulVec, dotProduct, Finset.mul_sum, ← mul_assoc, scoreSigns, card_idx]
  field_simp

/-- The actual Born probability for the one-query XOR word is the affine source score. -/
theorem source_query_acceptance {n : ℕ} (z : PIdx n → Bool) :
    sourceAcceptProb z =
      (1 + scoreSigns (fun i => z (Sum.inl i)) (fun j => z (Sum.inr j))) / 2 := by
  rw [sourceAcceptProb, source_xor_run, measureProb_tensorState_left normalized_minus]
  simp only [MeasureProb, Finset.sum_product, Finset.sum_singleton, BornProb,
    source_zero_amplitude, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hN : 0 < (N n : ℝ) := by unfold N; positivity
  have hterm (i : Idx n) :
      ((Real.sqrt (N n : ℝ))⁻¹ * (sourceBranch z false i + sourceBranch z true i) / 2) ^ 2 =
        (sourceBranch z false i ^ 2 + sourceBranch z true i ^ 2 +
          2 * (sourceBranch z false i * sourceBranch z true i)) / (4 * N n) := by
    rw [div_pow, mul_pow, inv_pow, Real.sq_sqrt hN.le]
    field_simp
    ring
  simp_rw [hterm]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    source_branch_mass, source_branch_mass, source_branch_overlap]
  field_simp
  ring

/-- Under the two source input laws, the actual acceptance probabilities differ by at least ε/4. -/
theorem source_query_acceptance_gap (n : ℕ) (hn : 1 ≤ n) :
    eps n / 4 ≤ (∫ z, sourceAcceptProb z ∂forrelD n (eps n)) -
      ∫ z, sourceAcceptProb z ∂uniformSigns (PIdx n) := by
  have hp (z : PIdx n → Bool) : sourceAcceptProb z = (1 + roundedScore z) / 2 := by
    rw [source_query_acceptance, rounded_score_eq_source]
  simp_rw [hp]
  exact affine_score_gap n hn

/-- Scoring control zero as positive and control one as negative gives the source gap ε/2. -/
theorem source_query_signed_gap (n : ℕ) (hn : 1 ≤ n) :
    eps n / 2 ≤ |(∫ z, (2 * sourceAcceptProb z - 1) ∂forrelD n (eps n)) -
      ∫ z, (2 * sourceAcceptProb z - 1) ∂uniformSigns (PIdx n)| := by
  have he (z : PIdx n → Bool) : 2 * sourceAcceptProb z - 1 = roundedScore z := by
    rw [source_query_acceptance, rounded_score_eq_source]
    ring
  simp_rw [he]
  exact (signed_score_gap n hn).trans (le_abs_self _)

end Qatlib.Papers.BQPvsPHRaz18.OracleSep
