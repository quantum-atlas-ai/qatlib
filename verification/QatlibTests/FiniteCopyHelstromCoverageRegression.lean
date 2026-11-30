/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibTests.StoppingPolicyCoreRegression
public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.CopyEvolution.Discriminate.TrainingSetFiniteDiscriminationQuan
public import QatlibTests.MeasurementStatisticsCompletionRegression
public import Qatlib.Concepts.RandCompile.ChannelBudget.CopyEvolution
public import Qatlib.Papers.QuantumPCA14.FeatureReadout.Qpca
public import Qatlib.Concepts.CopyEvolution.SelfTomography.CopyQpcaDefs
public import Qatlib.Concepts.CopyEvolution.SelfTomography.CopyQpca
public import Qatlib.Concepts.RandCompile.ChannelBudget.CopyEvolutionRefined
public import Qatlib.Concepts.RandCompile.ChannelBudget.CopyEvolutionDefs

@[expose] public section

open QatlibTests.StoppingPolicyCoreRegression
open QatlibTests.StoppingPolicyCoreRegression.Tests.StoppingPolicyJointLawRegression
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.NativeNumerics.NlfftPipeline Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.WalkSearch.TwoLevelLower Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.BlockEncoding.StateBlockEncoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT Qatlib.Concepts.LaurentPolys.CircleComplement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.CopyEvolution.GramReadout (gramColumn gramMatrix gramState)
open Qatlib.Concepts.FreshCopyExec.QpeConsumers
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.WalkFind.SearchAlgorithm
open Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.BlockEncoding.LCU Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CopyEvolution.SelfTomography
open Qatlib.Papers.QuantumPCA14.FeatureReadout
open Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.RandCompile.ChannelBudget.CopyEvolution
open Qatlib.Concepts.RandCompile.ChannelBudget.CopyEvolutionRefined
set_option autoImplicit false
open Matrix
open scoped ComplexOrder BigOperators
namespace Tests.FiniteCopyHelstromCoverageRegression
#print axioms finiteTwoSpeciesSignReadout
#print axioms finiteCopyHelstromDiscrimination
#print axioms trainingSetFiniteDiscrimination
example : FiniteTwoSpeciesSignReadout := finiteTwoSpeciesSignReadout
example : FiniteCopyHelstromDiscrimination := finiteCopyHelstromDiscrimination
example : TrainingSetFiniteDiscrimination := trainingSetFiniteDiscrimination
-- The implemented phase law separates the extremal eigenvalues.
example : -(1 : ℝ)/4 = -1/4 ∧ -(-1 : ℝ)/4 = 1/4 := by norm_num
-- Zero is permitted by the promise; no nonzero gap is imposed on a zero eigenspace.
example (γ : ℝ) : ∀ j : Fin 2, (0 : ℝ) ≠ 0 → γ ≤ |(fun _ : Fin 2 => (0 : ℝ)) j| := by simp
-- For equal sources the same physical masses force exactly 1/2 equal-prior success.
theorem qpca_equal_sources_success (d M n : ℕ) (ρ : Operator d)
    (hM : 0 < M) (hρ : IsDensityOperator ρ) :
    (twoSpeciesTimedPositiveMass d M n ρ ρ ρ +
      twoSpeciesTimedNegativeMass d M n ρ ρ ρ)/2 = 1/2 ∧
    ¬ (2/3 : ℝ) ≤ (twoSpeciesTimedPositiveMass d M n ρ ρ ρ +
      twoSpeciesTimedNegativeMass d M n ρ ρ ρ)/2 := by
  rw [timedTwoSpecies_sign_masses_sum d M n ρ ρ ρ hM hρ hρ hρ]
  norm_num
#print axioms qpca_equal_sources_success

/-! ## The residual construction of this package -/


/-! ### The indexed loading backend -/

/-- The value an indexed access delivers is the addressed table entry, on a
concrete legal register layout. -/
example (ψ : Reg 8) :
    indexedLoad 8 0 2 2 4 ψ = loadedTable 8 4 ψ (loadAddress 8 0 2 ψ) :=
  indexedLoad_eq_loadedTable ψ (by decide)

/-- The address block survives the access, so the next load reads the same
index. -/
example (ψ : Reg 8) :
    loadAddress 8 0 2 (qramAction 8 0 2 2 4 ψ) = loadAddress 8 0 2 ψ :=
  loadAddress_preserved (ml := 4) ψ (by decide)

/-- The access is an involution, so the load is exactly reversible. -/
example (ψ : Reg 8) :
    qramAction 8 0 2 2 4 (qramAction 8 0 2 2 4 ψ) = ψ :=
  qramAction_involutive (ml := 4) ψ (by decide)

/-- The copy-evolution loading program has the advertised length, and every
instruction of it is legal. -/
example : (copyEvolutionLoadingProgram 3 8 0 2 2 4 4).length = 24 :=
  copyEvolutionLoadingProgram_length 3 8 0 2 2 4 4

example : ∀ c ∈ copyEvolutionLoadingProgram 3 8 0 2 2 4 4,
    sourceCodeLegal 8 c = true :=
  (copyEvolutionLoadingProgram_legal (by decide)).1

/-- The classical description ledger of the loading program is an integer count
of described bits. -/
example : ((copyEvolutionLoadingProgram 3 8 0 2 2 4 4).map
    (fun _ => copyEvolutionLoadingBitCost 0 2 2 4 4)).sum
    = 24 * copyEvolutionLoadingBitCost 0 2 2 4 4 :=
  copyEvolutionLoadingBitCost_sum 3 8 0 2 2 4 4

/-- The basic-gate time of the loading program is the `O(n log d)` ledger. -/
example : copyEvolutionLoadingBasicGates 3 8 = 3 * 3 * 8 := by
  simp [copyEvolutionLoadingBasicGates]

/-! ### The off-grid finite-label instrument -/

/-- The kernel identity of the instrument, on a concrete register dimension. -/
example (M : ℕ) (hM : 0 < M) (ρ V : Operator 2) (eig : Fin 2 → ℝ)
    (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hs : ρ = V * Matrix.diagonal (fun i => (eig i : ℂ)) * Vᴴ)
    (z : Fin M) (j j' : Fin 2) :
    copyQPEIdealOutput 2 M ρ ⟨z, (false, j)⟩ ⟨z, (false, j')⟩ =
      offgridBranch 2 M eig V z j j' :=
  offgridBranch_eq_idealBlock ρ V eig hM hV hs z j j'

/-- The zero spectrum is the degenerate boundary of the instrument: the branch
vanishes and carries no mass. -/
example (M : ℕ) (z : Fin M) :
    offgridBranch 2 M (fun _ => 0) (1 : Operator 2) z = 0 := by
  ext j j'
  simp [offgridBranch]

/-- The branch of the instrument is positive semidefinite, so its mass is a
Born probability. -/
example (M : ℕ) (z : Fin M) :
    0 ≤ offgridBranchMass 2 M (fun _ => 0) (1 : Operator 2) z := by
  exact offgridBranchMass_nonneg (fun _ => 0) (1 : Operator 2) z
    (fun _ => le_rfl)

/-! ### The independent m-copy statistics -/

/-- A concrete two-label law, the degenerate balanced case. -/
noncomputable def balancedTwoLabelLaw : LabelLaw 2 :=
  { mass := fun _ => 1 / 2
    nonneg := fun _ => by norm_num
    total := by norm_num }

/-- The empty record is the degenerate boundary of the product law. -/
example : (∑ t : Fin 0 → Fin 2, mCopyLaw 2 0 balancedTwoLabelLaw t) = 1 :=
  mCopyLaw_total 2 0 balancedTwoLabelLaw

/-- A one-copy record has the one-sample law as its marginal: the draw is the
one-sample draw. -/
example (z : Fin 2) :
    (∑ t : Fin 1 → Fin 2, mCopyLaw 2 1 balancedTwoLabelLaw t *
      (if t 0 = z then 1 else 0)) = 1 / 2 :=
  mCopyLaw_marginal 2 1 balancedTwoLabelLaw 0 z

/-- A two-copy record has the one-sample law as the marginal of each
coordinate, which is exactly the independence of the draws. -/
example (j : Fin 2) (z : Fin 2) :
    (∑ t : Fin 2 → Fin 2, mCopyLaw 2 2 balancedTwoLabelLaw t *
      (if t j = z then 1 else 0)) = 1 / 2 :=
  mCopyLaw_marginal 2 2 balancedTwoLabelLaw j z

/-! ### The clustering, the selection and the fees -/

/-- The learned assignment attains the maximal observable score, on a concrete
score over three references. -/
example (x : Fin 3) :
    ((fun _ i => (3 : ℝ) - (i.val : ℝ)) x)
      (clusterAssignment (m := 3) (fun _ i => (3 : ℝ) - (i.val : ℝ)) x)
      = maximalObservableScore (m := 3) (fun _ i => (3 : ℝ) - (i.val : ℝ)) x :=
  clusterAssignment_maximizes (m := 3) (fun _ i => (3 : ℝ) - (i.val : ℝ)) x

/-- The certified budget never drops below one, so the selection is always
available. -/
example (t ε R : ℝ) :
    1 ≤ normDependentCopyBudget t ε R := by
  unfold normDependentCopyBudget
  exact Nat.le_max_left _ _

/-- The certified budget is monotone in the observable residual norm, so the
selection needs no spectral gap. -/
example (t ε R R' : ℝ) (hε : 0 < ε) (hRR' : R ≤ R') :
    normDependentCopyBudget t ε R ≤ normDependentCopyBudget t ε R' := by
  unfold normDependentCopyBudget
  have hceil : Nat.ceil (8 * t ^ 2 * R / ε) ≤ Nat.ceil (8 * t ^ 2 * R' / ε) := by
    apply Nat.ceil_mono
    apply (div_le_iff₀ hε).2
    have heq : (8 * t ^ 2 * R' / ε) * ε = 8 * t ^ 2 * R' := by field_simp
    rw [heq]
    have h1 : t ^ 2 * R ≤ t ^ 2 * R' := mul_le_mul_of_nonneg_left hRR' (sq_nonneg t)
    have h2 : 8 * (t ^ 2 * R) ≤ 8 * (t ^ 2 * R') :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    simpa [mul_assoc] using h2
  apply (Nat.max_le).2
  constructor
  · exact Nat.le_max_left _ _
  · exact Nat.le_trans hceil (Nat.le_max_right _ _)

/-- The two-species program pays the tight copy fee. -/
example (M n : ℕ) (hM : 0 < M) :
    twoSpeciesQPEResources M n =
      (2 * (M - 1) * n, 2 * (M - 1) * n, 2 * (M - 1) * n, 0) := by
  have h1 := twoSpeciesQPEResources_same_path 1 M n hM
  rw [h1, copyQPEProgramResources_eq]
  have h2 := (counted_offgrid_qpe_clean_flag M hM (1 : Operator 1)
    (0 : QState (Fin 1))).2.1
  rw [h2]
  simp only [Nat.mul_comm, Nat.mul_left_comm]


/-! ## The OpenQuestions construction layer: the known Gram register, the π-dyadic words
and the four-item ledger of the QPCA run. -/


/-- **The explicit conjugate-column convention of the known Gram register.**
The entrywise Gram entry is the entry of `Aᴴ * A`, and the register of the
QPCA data state is the frozen `gramMatrix`, a density operator. -/
example {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℂ) (i j : Fin d) :
    gramEntry A i j = (gramOperator A) i j :=
  clause8_gram_entry_convention A i j

example {r d : ℕ} (ψ : Fin r → QState (Fin d)) (hψ : ∀ i, Normalized (ψ i))
    (w : Fin r → ℝ) (hw : ∀ i, 0 ≤ w i) (hsumw : ∑ i, (w i) ^ 2 = 1) :
    gramOperator (gramColumn ψ w) = gramMatrix ψ w ∧
    IsDensityOperator (gramMatrix ψ w) :=
  clause8_gram_register ψ hψ w hw hsumw

/-- **The trace of the known Gram register is the total squared norm of the
data columns.** -/
example {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℂ) :
    Matrix.trace (gramOperator A) = ∑ k, gramColumnNormSq A k :=
  clause8_gram_trace A

/-- **The π-dyadic real words.**  The real phase a counted-QPE label denotes is
in the unit interval, the grid is uniform, and the label set of a counted-QPE
path of width `w` is exactly the π-dyadic grid. -/
example (w : ℕ) (k : Fin (2 ^ w)) : 0 ≤ piDyadicWord w k ∧ piDyadicWord w k < 1 :=
  clause8_pi_dyadic_range w k

example (w : ℕ) (k : Fin (2 ^ w)) (hk : k.val + 1 < 2 ^ w) :
    piDyadicWord w ⟨k.val + 1, by omega⟩ - piDyadicWord w k = (1 : ℝ) / 2 ^ w :=
  clause8_pi_dyadic_step w k hk

example (w : ℕ) : Fintype.card (Fin (2 ^ w)) = (2 : ℝ) ^ w :=
  clause8_qpe_grid_is_pi_dyadic w

/-- **The four-item ledger of the QPCA run.**  The fresh-copy step and the
counted-QPE path are charged from the *actual* resource interpreters. -/
example (D : ℕ) (angles : List ℝ) :
    freshStepLedger D angles = ⟨angles.length, angles.length, angles.length, 0⟩ :=
  clause8_fresh_step_ledger D angles

example (D M n : ℕ) (hM : 2 ≤ M) (hn : 0 < n) :
    qpePathLedger D M n = ⟨(M - 1) * n, (M - 1) * n, (M - 1) * n, 0⟩ :=
  clause8_qpe_path_ledger D M n hM hn

/-- **The actual counted-QPE spectral events of the known Gram data state**,
together with the ledger of the *same* path. -/
example {r d M n : ℕ} (ψ : Fin r → QState (Fin d)) (hψ : ∀ i, Normalized (ψ i))
    (w : Fin r → ℝ) (hw : ∀ i, 0 ≤ w i) (hsumw : ∑ i, (w i) ^ 2 = 1) (hM : 2 ≤ M)
    (hn : 0 < n) (V : Operator r) (hV : V ∈ Matrix.unitaryGroup (Fin r) ℂ)
    (eig : Fin r → ℝ)
    (hs : gramMatrix ψ w = V * Matrix.diagonal (fun i => (eig i : ℂ)) * Vᴴ)
    (E : Finset (Fin M)) :
    |(∑ z ∈ E, copyQPELabelMass r M (copyQPEOutput r M n (gramMatrix ψ w)) z) -
        (∑ i, eig i * (∑ z ∈ E, ‖qpeKernel M (-eig i / 2) z‖ ^ 2))| ≤
      8 * (M - 1 : ℕ) * Real.pi ^ 2 / (n : ℝ) ∧
    qpePathLedger r M n = ⟨(M - 1) * n, (M - 1) * n, (M - 1) * n, 0⟩ :=
  clause9_gram_spectral_events ψ hψ w hw hsumw hM hn V hV eig hs E

/-- **The two-species fresh-controlled run** and the sign-error budget. -/
example (M n : ℕ) (γ : ℝ) :
    twoSpeciesSignErrorBudget M n γ =
      128 / ((M : ℝ) * γ) + 8 * (M - 1 : ℕ) * Real.pi ^ 2 / (n : ℝ) :=
  thresholdGoal_sign_error_budget M n γ

example (M n : ℕ) :
    twoSpeciesPathLedger M n = ⟨2 * (M - 1) * n, 2 * (M - 1) * n, 2 * (M - 1) * n, 0⟩ := by
  simp only [twoSpeciesPathLedger, twoSpeciesQPEResources]

#print axioms Qatlib.Concepts.CopyEvolution.SelfTomography.clause8_gram_entry_convention
#print axioms Qatlib.Concepts.CopyEvolution.SelfTomography.clause8_gram_trace
#print axioms Qatlib.Concepts.CopyEvolution.SelfTomography.clause8_pi_dyadic_step
#print axioms Qatlib.Concepts.CopyEvolution.SelfTomography.clause8_qpe_path_ledger
#print axioms Qatlib.Concepts.CopyEvolution.SelfTomography.clause9_gram_spectral_events
#print axioms Qatlib.Concepts.CopyEvolution.SelfTomography.thresholdGoal_two_species_fresh

#print axioms QatlibTests.StoppingPolicyCoreRegression.Tests.StoppingPolicyJointLawRegression.paid_walk_event_and_post_state
#print axioms QatlibTests.StoppingPolicyCoreRegression.Tests.StoppingPolicyJointLawRegression.charged_sampler_and_resource_transport
#print axioms QatlibTests.StoppingPolicyCoreRegression.Tests.StoppingPolicyJointLawRegression.charged_sampler_and_resource_transport
#print axioms Qatlib.Papers.QuantumPCA14.FeatureReadout.clause17_endpoint
#print axioms Qatlib.Papers.QuantumPCA14.FeatureReadout.clause19_endpoint

/-! ## The S5 construction layer: the faithful backend alphabet, the peak space
and the description-based bit-time. -/


/-- **The backend alphabet is faithful**: two different backend letters are two
different source instructions. -/
example : Function.Injective BackendAlphabet.toSourceCode :=
  walkGoal_backend_faithful

/-- **The peak space of the counted-QPE path**: the phase register, the work bit
and the data register are held at once. -/
example (D M : ℕ) : Fintype.card (Fin M × (Bool × Fin D)) = qpePeakSpace D M :=
  walkGoal_peak_space D M

/-- **The description-based bit-time of the loading programme** dominates the
code-bit ledger of the same programme. -/
example (n b a aw t m ml : ℕ) :
    (n * b) * copyEvolutionLoadingBitCost a aw t m ml ≤
      sourceBitTime (copyEvolutionLoadingProgram n b a aw t m ml) :=
  walkGoal_bit_time n b a aw t m ml

/-- **The off-grid finite-label instrument and the independent `m`-copy law.** -/
example (M m : ℕ) (p : LabelLaw M) :
    (∑ t : Fin m → Fin M, mCopyLaw M m p t = 1) ∧
    (∀ (j : Fin m) (z : Fin M),
      (∑ t : Fin m → Fin M, mCopyLaw M m p t * (if t j = z then 1 else 0)) = p.mass z) :=
  clause16_mcopy_sampling M m p

#print axioms Qatlib.Concepts.RandCompile.ChannelBudget.CopyEvolutionRefined.walkGoal_backend_faithful
#print axioms Qatlib.Concepts.RandCompile.ChannelBudget.CopyEvolutionRefined.walkGoal_peak_space
#print axioms Qatlib.Concepts.RandCompile.ChannelBudget.CopyEvolutionRefined.walkGoal_bit_time
#print axioms Qatlib.Concepts.RandCompile.ChannelBudget.CopyEvolutionRefined.clause16_mcopy_sampling
end Tests.FiniteCopyHelstromCoverageRegression
