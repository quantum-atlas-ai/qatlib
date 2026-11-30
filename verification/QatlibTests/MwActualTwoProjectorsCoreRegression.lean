/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
public import Qatlib.Foundations.InstrumentCore.Measurement.Basic
public import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
public import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
public import Qatlib.Foundations.PureStateMath.Qubit
public import Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexityDefs
public import Qatlib.Concepts.QueryComplexity.DegreeMethod.MwActualTwoProjectors
public import Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexity
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexity
open Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexityDefs
open Qatlib.Concepts.QueryComplexity.DegreeMethod.MwActualTwoProjectors
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.PureStateMath

namespace QatlibTests.MwActualTwoProjectorsCoreRegression
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.ProbabilityCore.Concentration.FiniteDecisionTree
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.TrotterFormula.SuzukiFourth.IsPhase
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces

/-!
Strict consumer of the record of the two actual projectors.
`rotation` is an explicit finite two-dimensional verifier macro; it does not
claim that `3/5`, `4/5` can be exactly synthesised by a fixed Clifford+T finite
word. This instance tests the accept event `{0}`, and the clean state is
QAtlaslib.Concepts.MbqcFlow.FlowDecision.Ket 0.
`majority` acts on the agreement bits of adjacent actual projection outcomes, not
on raw outcome counts.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Stage.MwActualTwoProjectors.Regression

open Matrix Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
open scoped BigOperators Classical

def rotation : Matrix (Fin 2) (Fin 2) ℂ := !![3/5, -(4/5); 4/5, 3/5]
def accept : Finset (Fin 2) := {0}
def ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2) := Qatlib.Foundations.PureStateMath.Ket 0
def Q : Matrix (Fin 2) (Fin 2) ℂ := Qatlib.Foundations.InstrumentCore.Measurement.Projector accept
def P : Matrix (Fin 2) (Fin 2) ℂ := pulledAccept rotation accept
def p0 : ℝ := 9/25

/-- Verifies the `rotation_unitary` regression under its original hypotheses. -/
theorem rotation_unitary : rotation ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rotation, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.one_apply, map_ofNat]

/-- Verifies the `P_matrix` regression under its original hypotheses. -/
theorem P_matrix : P = !![9/25, -(12/25); -(12/25), 16/25] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [P, pulledAccept, rotation, accept, Qatlib.Foundations.InstrumentCore.Measurement.Projector, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, map_ofNat]

/-- Verifies the `Q_matrix` regression under its original hypotheses. -/
theorem Q_matrix : Q = !![1, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Q, accept, Qatlib.Foundations.InstrumentCore.Measurement.Projector]

/-- Verifies the `P_projector` regression under its original hypotheses. -/
theorem P_projector : Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.IsOrthogonalProjector P :=
  pulledAccept_projector rotation accept rotation_unitary

/-- Verifies the `Q_projector` regression under its original hypotheses. -/
theorem Q_projector : Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.IsOrthogonalProjector Q := Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.projector_isOrthogonalProjector accept

/-- Verifies the `P_not_diagonal` regression under its original hypotheses. -/
theorem P_not_diagonal (d : Fin 2 → ℂ) : P ≠ Matrix.diagonal d := by
  intro h
  have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) h
  rw [P_matrix] at h01
  norm_num [Matrix.diagonal_apply] at h01

/-- Verifies the `P_ne_Q` regression under its original hypotheses. -/
theorem P_ne_Q : P ≠ Q := by
  intro h
  have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) h
  rw [P_matrix, Q_matrix] at h01
  norm_num at h01

/-- Verifies the `P_ne_complement` regression under its original hypotheses. -/
theorem P_ne_complement : P ≠ 1 - Q := by
  intro h
  have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) h
  rw [P_matrix, Q_matrix] at h01
  norm_num [Matrix.sub_apply, Matrix.one_apply] at h01

/-- Verifies the `ψ_normalized` regression under its original hypotheses. -/
theorem ψ_normalized : Qatlib.Foundations.PureStateMath.Normalized ψ := Qatlib.Foundations.PureStateMath.normalized_ket (0 : Fin 2)

/-- Verifies the `clean_ψ` regression under its original hypotheses. -/
theorem clean_ψ : Q *ᵥ ψ = ψ := by
  rw [Q_matrix]
  ext i
  fin_cases i <;> norm_num [ψ, Qatlib.Foundations.PureStateMath.Ket, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Verifies the `eigen_ψ` regression under its original hypotheses. -/
theorem eigen_ψ : Q *ᵥ (P *ᵥ ψ) = (p0 : ℂ) • ψ := by
  rw [P_matrix, Q_matrix]
  ext i
  fin_cases i <;>
    norm_num [p0, ψ, Qatlib.Foundations.PureStateMath.Ket, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Pi.smul_apply, smul_eq_mul]

/-- Verifies the `p0_interval` regression under its original hypotheses. -/
theorem p0_interval : p0 ∈ Set.Icc 0 1 := by norm_num [p0]

/-- `λ` is derived from the Born mass of the same actual `rotation`/event. -/
theorem actual_initial_acceptance : Qatlib.Foundations.PureStateMath.MeasureProb (rotation *ᵥ ψ) accept = p0 := by
  rw [← pulledAccept_probability rotation accept rotation_unitary ψ]
  change Qatlib.Foundations.PureStateMath.MeasureProb (P *ᵥ ψ) Finset.univ = p0
  rw [same_mass Q P Q_projector P_projector ψ p0 clean_ψ eigen_ψ]
  have hm : Qatlib.Foundations.PureStateMath.MeasureProb ψ Finset.univ = 1 := ψ_normalized
  rw [hm, mul_one]

/-- Splits finite records with an explicit `cons` equivalence; avoids relying on the `Fin` function enumeration tactic. -/
theorem sum_bool_vectors_succ (n : ℕ) (f : (Fin (n+1) → Bool) → ℝ) :
    (∑ z : Fin (n+1) → Bool, f z) =
      ∑ b : Bool, ∑ zs : Fin n → Bool, f (Fin.cons b zs) := by
  have h := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f
  simpa only [Fintype.sum_prod_type, Fin.consEquiv, Equiv.coe_fn_mk] using h.symm

def majority1 (z : Fin 1 → Bool) : Prop := z 0 = true
def majority3 (z : Fin 3 → Bool) : Prop :=
  (z 0 && z 1) || (z 0 && z 2) || (z 1 && z 2) = true

/-- The one-round threshold mass of the same Bernoulli agreement record. -/
theorem majority1_mass (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    eventMass (recordLaw 1 p hp) majority1 = p := by
  simp only [eventMass, Finset.sum_filter]
  rw [sum_bool_vectors_succ 0]
  simp [majority1, recordLaw, independent, Qatlib.Concepts.QueryComplexity.DegreeMethod.bernoulli, Fin.cons_zero]

/-- The genuine three-round majority law; this is the threshold on the agreement bits, not a majority of raw projection outcomes. -/
theorem majority3_mass (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    eventMass (recordLaw 3 p hp) majority3 = 3*p^2 - 2*p^3 := by
  have h1 (b : Bool) (zs : Fin 2 → Bool) : (Fin.cons b zs : Fin 3 → Bool) 1 = zs 0 := rfl
  have h2 (b : Bool) (zs : Fin 2 → Bool) : (Fin.cons b zs : Fin 3 → Bool) 2 = zs 1 := rfl
  have h10 (b : Bool) (zs : Fin 1 → Bool) : (Fin.cons b zs : Fin 2 → Bool) 1 = zs 0 := rfl
  simp only [eventMass, Finset.sum_filter]
  rw [sum_bool_vectors_succ 2]
  simp_rw [sum_bool_vectors_succ 1, sum_bool_vectors_succ 0]
  simp [majority3, recordLaw, independent, Qatlib.Concepts.QueryComplexity.DegreeMethod.bernoulli,
    Fin.prod_univ_succ, Fin.cons_zero, h1, h2, h10]
  ring

/-- Connects the one-round threshold mass to the same actual projection execution. -/
theorem actual_one : recordEvent P Q ψ 1 majority1 = 9/25 := by
  rw [record_event_probability P Q P_projector Q_projector ψ p0 p0_interval
    clean_ψ eigen_ψ ψ_normalized, majority1_mass]
  rfl

/-- `3*(9/25)^2 - 2*(9/25)^3 = 4617/15625`, strictly different from the one-round `9/25`. -/
theorem actual_three : recordEvent P Q ψ 3 majority3 = 4617/15625 := by
  rw [record_event_probability P Q P_projector Q_projector ψ p0 p0_interval
    clean_ψ eigen_ψ ψ_normalized, majority3_mass]
  norm_num [p0]

/-- Verifies the `actual_rounds_differ` regression under its original hypotheses. -/
theorem actual_rounds_differ :
    recordEvent P Q ψ 3 majority3 < recordEvent P Q ψ 1 majority1 := by
  rw [actual_three, actual_one]
  norm_num

/-- Each agreement record corresponds to the raw actual outcomes; an arbitrary iid input law cannot be substituted. -/
theorem raw_record_probability {n : ℕ} (z : Fin n → Bool) :
    Qatlib.Foundations.PureStateMath.MeasureProb (alternatingState P Q true (outcomeRecord true (List.ofFn z)) ψ)
      Finset.univ = (recordLaw n p0 p0_interval).prob z := by
  rw [alternating_eq_branch, agreement_outcome]
  exact record_probability P Q P_projector Q_projector ψ p0 p0_interval
    clean_ψ eigen_ψ ψ_normalized z

/-- The actual verifier at `λ = 1` is the identity with accept event `{0}`. -/
theorem identity_pulled : pulledAccept (1 : Matrix (Fin 2) (Fin 2) ℂ) accept = Q := by
  simp [pulledAccept, Q]

def flip : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;1,0]

/-- Verifies the `flip_unitary` regression under its original hypotheses. -/
theorem flip_unitary : flip ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [flip, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.one_apply]

/-- The actual verifier at `λ = 0` is the flip with accept event `{0}`; there is no division by zero. -/
theorem flip_pulled : pulledAccept flip accept = 1-Q := by
  rw [Q_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pulledAccept, flip, accept, Qatlib.Foundations.InstrumentCore.Measurement.Projector, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.one_apply]

/-- Verifies the `endpoint_one_eigen` regression under its original hypotheses. -/
theorem endpoint_one_eigen : Q *ᵥ (Q *ᵥ ψ) = (1 : ℂ) • ψ := by
  rw [clean_ψ, clean_ψ, one_smul]

/-- Verifies the `endpoint_zero_eigen` regression under its original hypotheses. -/
theorem endpoint_zero_eigen : Q *ᵥ ((1-Q) *ᵥ ψ) = (0 : ℂ) • ψ := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, clean_ψ, sub_self,
    Matrix.mulVec_zero, zero_smul]

/-- Verifies the `endpoint_one_three` regression under its original hypotheses. -/
theorem endpoint_one_three : recordEvent Q Q ψ 3 majority3 = 1 := by
  rw [record_event_probability Q Q Q_projector Q_projector ψ 1 (by norm_num)
    clean_ψ endpoint_one_eigen ψ_normalized, majority3_mass]
  norm_num

/-- Verifies the `endpoint_zero_three` regression under its original hypotheses. -/
theorem endpoint_zero_three : recordEvent (1-Q) Q ψ 3 majority3 = 0 := by
  rw [record_event_probability (1-Q) Q (Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws.isOrthogonalProjector_compl Q_projector)
    Q_projector ψ 0 (by norm_num) clean_ψ endpoint_zero_eigen ψ_normalized,
    majority3_mass]
  norm_num

/-- The number of rounds feeds directly into the exponential error bound of the same actual process. -/
theorem actual_threshold_error (n : ℕ) (hn : 0 < n) :
    recordEvent P Q ψ n (fun z => n * (1/2 : ℝ) ≤ agreements z) ≤
      2 * Real.exp (-2 * (n * (7/50 : ℝ)) ^ 2 / n) := by
  exact threshold_soundness P Q P_projector Q_projector ψ p0 p0_interval
    clean_ψ eigen_ψ ψ_normalized n hn (1/2) (7/50) (by norm_num) (by norm_num [p0])

/-- A non-eigenstate input uses a genuine spectral mixture; its original acceptance mean cannot be plugged into the independent law. -/
def mixedWitness : Qatlib.Foundations.PureStateMath.QState (Fin 2) := ![3/5, 4/5]

/-- Verifies the `mixed_normalized` regression under its original hypotheses. -/
theorem mixed_normalized : Qatlib.Foundations.PureStateMath.Normalized mixedWitness := by
  norm_num [Qatlib.Foundations.PureStateMath.Normalized, mixedWitness, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq]

/-- Verifies the `mixed_three` regression under its original hypotheses. -/
theorem mixed_three : recordEvent Q 1 mixedWitness 3 majority3 = 9/25 := by
  let t : Fin 2 → ℝ := ![1, 0]
  have ht : ∀ j, t j ∈ Set.Icc 0 1 := by intro j; fin_cases j <;> norm_num [t]
  have hId : Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.IsOrthogonalProjector (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    exact ⟨one_mul _, by change star (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1; simp⟩
  have hA : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp [Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry]
  have hdiag : (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * Q * 1 =
      diagonal (fun j => (t j : ℂ)) := by
    rw [Q_matrix]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [t, diagonal_apply]
  rw [Qatlib.Concepts.QueryComplexity.DegreeMethod.MwActualTwoProjectors.clean_event_mixture 1 Q hId Q_projector 1 t ht hA (by simp) hdiag mixedWitness
    (by simp)]
  simp_rw [majority3_mass]
  norm_num [t, mixedWitness, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq]

/-- Verifies the `mixed_initial` regression under its original hypotheses. -/
theorem mixed_initial : Qatlib.Foundations.PureStateMath.MeasureProb mixedWitness accept = 9/25 := by
  norm_num [Qatlib.Foundations.PureStateMath.MeasureProb, accept, Qatlib.Foundations.PureStateMath.BornProb, mixedWitness, Complex.sq_norm, Complex.normSq]

/-- Verifies the `mixed_is_not_iid_at_mean` regression under its original hypotheses. -/
theorem mixed_is_not_iid_at_mean :
    recordEvent Q 1 mixedWitness 3 majority3 ≠
      eventMass (recordLaw 3 (9/25) (by norm_num)) majority3 := by
  rw [mixed_three, majority3_mass]
  norm_num

end Qatlib.Stage.MwActualTwoProjectors.Regression

namespace Qatlib.Stage.MwActualTwoProjectors
open Matrix
open scoped Classical BigOperators
/-- The accept projector of the actual program on a fixed input. -/
noncomputable def programAcceptProjector (A : Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexityDefs.ClassicalOracle) (p : Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexityDefs.WitnessVerifierProgram) :=
  pulledAccept (Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexityDefs.programMatrix A p) (Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexityDefs.programOutputEvent p)

/-- The entire witness subspace that is clean for the fixed input and ancillas. -/
noncomputable def programCleanProjector (p : Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexityDefs.WitnessVerifierProgram) (x : Qatlib.Foundations.PureStateMath.Reg p.inputBits) :=
  cleanProjector (Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexity.witnessEmbed p x)

/-- Verifies the `program_projectors` regression under its original hypotheses. -/
theorem program_projectors (A : Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexityDefs.ClassicalOracle) (p : Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexityDefs.WitnessVerifierProgram)
    (x : Qatlib.Foundations.PureStateMath.Reg p.inputBits) :
    Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.IsOrthogonalProjector (programAcceptProjector A p) ∧
      Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.IsOrthogonalProjector (programCleanProjector p x) :=
  ⟨pulledAccept_projector _ _ (Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexity.programMatrix_unitary A p),
    cleanProjector_projector _ (Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexity.witnessEmbed_conjTranspose_mul p x)⟩

/-- Verifies the `program_probability` regression under its original hypotheses. -/
theorem program_probability (A : Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexityDefs.ClassicalOracle) (p : Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexityDefs.WitnessVerifierProgram)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Qatlib.Foundations.PureStateMath.Reg (Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexityDefs.programQubits p))) :
    Qatlib.Foundations.PureStateMath.MeasureProb (programAcceptProjector A p *ᵥ ψ) Finset.univ =
      Qatlib.Foundations.PureStateMath.MeasureProb (Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexityDefs.programRun A p ψ) (Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexityDefs.programOutputEvent p) :=
  pulledAccept_probability _ _ (Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexity.programMatrix_unitary A p) ψ

/-- Verifies the `program_initial_clean` regression under its original hypotheses. -/
theorem program_initial_clean (p : Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexityDefs.WitnessVerifierProgram)
    (x : Qatlib.Foundations.PureStateMath.Reg p.inputBits) (w : Qatlib.Foundations.PureStateMath.QState (Qatlib.Foundations.PureStateMath.Reg p.witnessBits)) :
    programCleanProjector p x *ᵥ (Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexity.witnessEmbed p x *ᵥ w) =
      Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexity.witnessEmbed p x *ᵥ w :=
  clean_embed _ (Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexity.witnessEmbed_conjTranspose_mul p x) w

/-- An actual standard finite-gate program; `H` acts on the witness bit, so witness preservation must not be misread as bitwise invariance. -/
def actualProgram : Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexityDefs.WitnessVerifierProgram where
  witnessBits := 1
  inputBits := 0
  ancillaBits := 1
  outputWire := 1
  instructions := [.fixed (.h 0), .fixed (.cx 0 1)]

/-- Verifies the `actualProgram_legal` regression under its original hypotheses. -/
theorem actualProgram_legal : Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexityDefs.witnessProgramLegal actualProgram := by
  norm_num [Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexityDefs.witnessProgramLegal, actualProgram, Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexityDefs.programQubits, Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexityDefs.instructionLegal,
    Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeLegal]

/-- Verifies the `actualProgram_frontier` regression under its original hypotheses. -/
theorem actualProgram_frontier (oracle : Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexityDefs.ClassicalOracle) :
    let U := Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexityDefs.programMatrix oracle actualProgram
    let E := Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexity.witnessEmbed actualProgram (fun i => Fin.elim0 i)
    let Q := cleanProjector E
    ∃ (A : Matrix (Qatlib.Foundations.PureStateMath.Reg (Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexityDefs.programQubits actualProgram))
        (CSProjectorSupport Q (cleanProjector_projector E
          (Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexity.witnessEmbed_conjTranspose_mul actualProgram (fun i => Fin.elim0 i)))) ℂ)
      (t : CSProjectorSupport Q (cleanProjector_projector E
          (Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexity.witnessEmbed_conjTranspose_mul actualProgram (fun i => Fin.elim0 i))) → ℝ),
      (∀ j, t j ∈ Set.Icc 0 1) ∧ Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry A ∧ A * Aᴴ = Q ∧
      (∀ (w : Qatlib.Foundations.PureStateMath.QState (Qatlib.Foundations.PureStateMath.Reg 1)) (z : List Bool),
        Qatlib.Foundations.PureStateMath.MeasureProb (alternatingState (pulledAccept U (Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexityDefs.programOutputEvent actualProgram))
          Q true (outcomeRecord true z) (E *ᵥ w)) Finset.univ =
          ∑ j, ‖(Aᴴ *ᵥ (E *ᵥ w)) j‖ ^ 2 * recordWeight (t j) z) ∧
      (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Qatlib.Foundations.PureStateMath.Reg (Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexityDefs.programQubits actualProgram)),
        ∃ w : Qatlib.Foundations.PureStateMath.QState (Qatlib.Foundations.PureStateMath.Reg 1), Q *ᵥ ψ = E *ᵥ w) :=
  Qatlib.Concepts.QueryComplexity.DegreeMethod.MwActualTwoProjectors.exists_clean_subspace_frame_for_alternating_record_law (Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexityDefs.programMatrix oracle actualProgram) (Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexityDefs.programOutputEvent actualProgram)
    (Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexity.witnessEmbed actualProgram (fun i => Fin.elim0 i))
    (Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexity.programMatrix_unitary oracle actualProgram)
    (Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexity.witnessEmbed_conjTranspose_mul actualProgram (fun i => Fin.elim0 i))

end Qatlib.Stage.MwActualTwoProjectors

end

end QatlibTests.MwActualTwoProjectorsCoreRegression
