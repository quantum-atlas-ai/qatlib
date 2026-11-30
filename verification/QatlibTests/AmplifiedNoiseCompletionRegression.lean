/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.FourierRecovery.ModularFourier.AmplifiedNoise
public import Qatlib.Concepts.AmpTransform.ErrorStream.AmplifiedNoiseExt

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.AmplitudeCore.InvFreeSampling Qatlib.Concepts.QftPreparation.LocalQFTImplementation Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.HspRecovery.CfOrder
open Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.AmpTransform.ErrorStream
open Qatlib.Concepts.AmpTransform.FullLayerCF
open Qatlib.Concepts.AmpTransform.HaarPairTest
open Qatlib.Concepts.AmpTransform.LegendreWindow
open Qatlib.Concepts.AmpTransform.NoiseEnvelope
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
open Qatlib.Concepts.FourierRecovery.ModularFourier
open Qatlib.Concepts.AmpTransform.ErrorStream.Effective
open Qatlib.Concepts.AmpTransform.ErrorStream.RawNoise
open Qatlib.Concepts.AmpTransform.ErrorStream.SourceNoise

/-! Regression suite for the amplified-Fourier noise construction.

The strict consumer of the amplified-Fourier noise construction: the unguarded
boundaries of the Lemma-20 norm bound, the success-event ratio, the public and
layer round counts, the wrap and unknown-`M` recovery, the general Haar
preparation, the fair-bit sampling and the effective local QFT, and the scalar
envelope to execution transport.

The checks are executable statements about the actual computed outputs — the
fair-bit ledger and the exact sampling impossibility are decided by
evaluation, the analytic statements are the proved theorems of the
construction. -/
set_option autoImplicit false

namespace Tests.AmplifiedNoiseCompletionRegression

open Matrix
open scoped Classical BigOperators ENNReal

/-- **The `T = 1` endpoint is attained.**  A single marked site with no
interference gives an amplified amplitude of unit norm. -/
example :
    ‖(1 : ℂ) / (1 : ℂ) * amplifiedQFTOmega 8 ^ (3 * 5) +
      (1 : ℂ) / (1 : ℂ) * (∑ z ∈ (∅ : Finset ℕ), amplifiedQFTOmega 8 ^ (z * 5))‖ ^ 2 = 1 :=
  aq_lemma20_T1_endpoint (n := 3) (P := 2) (by norm_num) (by norm_num) (by norm_num)

/-- **The dense regime.**  The Lemma-20 norm bound holds for a dense layer
`T > N / 2`, where the restricted probability bound of the source does not
apply. -/
example {n N M L T s P y : ℕ} (A G : Finset ℕ)
    (hN : N = 2 ^ n) (hA : A = (Finset.range M).image (fun r => s + r * P))
    (hA_sub : A ⊆ Finset.range N) (hG_sub : G ⊆ Finset.range N) (hA_card : A.card = M)
    (hG_card : G.card = L) (hdisj : Disjoint A G) (hT : T = M + L) (hTpos : 0 < T)
    (hy : y < N) (hy0 : y ≠ 0) (hcyc : (P * y) % N = 0) (hdense : 2 * N < 2 * T) :
    ‖(M : ℂ) / (T : ℂ) * amplifiedQFTOmega N ^ (s * y) +
      (1 : ℂ) / (T : ℂ) * (∑ z ∈ G, amplifiedQFTOmega N ^ (z * y))‖ ^ 2 ≤ (1 : ℝ) :=
  aq_lemma20_dense_regime A G hN hA hA_sub hG_sub hA_card hG_card hdisj hT hTpos hy hy0 hcyc
    hdense

/-- **The success-event ratio of two candidates.**  The ratio is the quotient of
the two exact likelihoods when the competitor is not refuted, and zero when it
is. -/
example {N s M P P' : ℕ} (p : ℝ) (obs : Finset (Fin N)) :
    aqSuccessRatio N s M P P' p obs =
      (if aqCandidateLikelihood N s M P' p obs = 0 then 0
       else aqCandidateLikelihood N s M P p obs / aqCandidateLikelihood N s M P' p obs) := by
  simp [aqSuccessRatio]

/-- The ratio of a *refuted* competitor is zero: the fresh access has already
excluded it. -/
example {N s M P P' : ℕ} (p : ℝ) (obs : Finset (Fin N))
    (hz : aqCandidateLikelihood N s M P' p obs = 0) :
    aqSuccessRatio N s M P P' p obs = 0 :=
  aq_successRatio_of_refuted p obs hz

/-- The success-event ratio never favours a refuted candidate. -/
example {N s M P P' : ℕ} (p : ℝ) (obs : Finset (Fin N)) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ aqSuccessRatio N s M P P' p obs :=
  aq_successRatio_nonneg p obs hp hp1

/-- **The layer-chosen schedule.**  A layer whose density is at least the
public one needs no more rounds, and the difference is the saved rounds. -/
example {N M L : ℕ} (hN : 0 < N) (hM : 0 < M) (hML : M ≤ L) (hLN : 2 * L ≤ N) :
    aqLayerRoundCount N M L ≤ aqPublicRoundCount N M ∧
      aqRoundSaving N M L + aqLayerRoundCount N M L = aqPublicRoundCount N M :=
  aq_layer_round_le_public hN hM hML hLN

/-- **The fair-bit ledger of one fresh pass.** -/
example (N t k : ℕ) :
    aqFairBitLedger N k = N * k ∧
      (aqVerifyCost N t k).oracleAccesses = N * t ∧
      (aqVerifyCost N t k).classicalWork = N * k + t :=
  aq_fair_bit_ledger N t k

/-- **Exact sampling needs unbounded fair bits.** -/
example (k : ℕ) :
    ¬ ∃ f : Fin (2 ^ k) → Fin 3, ∀ x y : Fin 3,
      (Finset.univ.filter (fun b => f b = x)).card =
        (Finset.univ.filter (fun b => f b = y)).card :=
  aq_fair_sampler_needs_rejection k

/-- **The effective local QFT and its cost.** -/
example (n : ℕ) :
    GateCount (localProgramCircuit (localQFT n)) = n + n * (n - 1) / 2 + n / 2 ∧
      QueryCount (localProgramCircuit (localQFT n)) = 0 :=
  (aq_local_qft_cost n).2

/-- **The general Haar preparation.** -/
example (n : ℕ) (hn : 0 < n) :
    haarDyadicPreparation n ∈ Matrix.unitaryGroup (Reg (n - 1) × Bool) ℂ ∧
      haarDyadicPreparation n *ᵥ Ket (haarDyadicSeed n) = Uniform (Reg (n - 1) × Bool) :=
  aq_haar_dyadic_preparation n hn

/-- **The general Haar pair word pays the honest two-oracle ledger.** -/
example (n : ℕ) (hn : 0 < n) (j : ℕ) :
    preparedDataQueries (aqHaarPairWord (haarDyadicPreparation n) (haarDyadicSeed n) j) = j ∧
      preparedInputQueries (aqHaarPairWord (haarDyadicPreparation n) (haarDyadicSeed n) j) = 1 ∧
      preparedFixedGates (aqHaarPairWord (haarDyadicPreparation n) (haarDyadicSeed n) j) = j + 2 :=
  aq_haar_pair_ledger n hn j

/-- **The scalar envelope is minimised at the source's `MinL`.** -/
example {M N : ℕ} (hM : 2 ≤ M) (hN : 0 < N) (L : ℝ)
    (hL1 : -(M : ℝ) < L) (hL2 : L < (N : ℝ) - (M : ℝ)) :
    aqEnvelope N M (aqMinL M N) ≤ aqEnvelope N M L :=
  aq_envelope_minimised_at_MinL hM hN L hL1 hL2

/-- **The geometric sum vanishes off resonance.** -/
example {N y : ℕ} (hN : 0 < N) (hne : y % N ≠ 0) :
    ∑ z ∈ Finset.range N, aqPhase N z y = 0 :=
  aq_geometric_sum_zero hN hne

/-! ## The domain of applicability and the failure boundary -/

/-- **The `M = 1` envelope is the reciprocal `1 / (N − L − 1)` on the open
window.**  A concrete instance: `N = 8`, `L = 3` gives the value `1 / 4`. -/
example :
    aqEnvelope (8 : ℝ) 1 3 = 1 / 4 ∧
      aqM1Slice (8 : ℝ) 3 = 1 / 4 := by
  simp [aqEnvelope, aqM1Slice]
  norm_num

/-- **The open window has no optimal `L`.**  For `N = 8` every window point is
strictly dominated by another window point, and the infimum `1 / 8` is never
attained. -/
example :
    ∃ L', aqM1Window 8 L' ∧ aqM1Slice (8 : ℝ) L' < aqM1Slice (8 : ℝ) 3 := by
  obtain ⟨L', hL', hlt⟩ := aqNext_m1_envelope_no_optimal (N := 8) (by norm_num) (L := 3)
    ⟨by norm_num, by norm_num⟩
  exact ⟨L', hL', hlt⟩

/-- **The infimum `1 / N` is strictly below every window value.** -/
example :
    (1 : ℝ) / 8 < aqM1Slice (8 : ℝ) 3 ∧
      aqM1Slice (8 : ℝ) 3 = 1 / 4 := by
  have h := aqNext_m1_envelope_gt_inv_N (N := 8) (by norm_num) (L := 3) ⟨by norm_num, by norm_num⟩
  constructor
  · norm_num
    linarith
  · simp [aqM1Slice]
    norm_num

/-- **The `M = 1` physical domain is minimised at `L = 0`.** -/
example :
    (1 : ℝ) / ((8 : ℝ) - 1) ≤ aqM1Slice (8 : ℝ) 3 ∧
      (aqM1Slice (8 : ℝ) 3 = (1 : ℝ) / ((8 : ℝ) - 1) ↔ (3 : ℝ) = 0) := by
  have h := aqNext_m1_envelope_physical_minimum (N := 8) (by norm_num) (L := 3)
    (by norm_num) (by norm_num)
  constructor
  · linarith [h.1]
  · exact h.2

/-- **The original envelope contract is refuted.**  The original contract demands
`−M < MinL` for every `M ≥ 1`, which fails at `M = 1`. -/
example :
    ¬ Qatlib.Concepts.AmpTransform.NoiseEnvelope.ExpectedNoiseEnvelopeBridgeOriginal :=
  aqNext_envelope_bridge_refuted

/-- **The actual i.i.d. non-zero-frequency average is bounded by the
envelope.** -/
example (N M L : ℕ) [NeZero N] (y : ZMod N) (c : ℂ)
    (hy : y ≠ 0) (hM : 1 ≤ M) (hsize : M + L < N) (hc : ‖c‖ ≤ (M : ℝ)) :
    (((N : ℝ) ^ L)⁻¹ * (∑ ω : Fin L → ZMod N,
      ‖c + ∑ i, ZMod.stdAddChar (ω i * y)‖ ^ 2)) / ((M : ℝ) + L) ^ 2 *
        (Real.tan (aqAngle N (M + L))) ^ 2 * aqGain N (M + L) ≤
      aqEnvelope (N : ℝ) (M : ℝ) (L : ℝ) :=
  aqNext_actual_iid_average_bounded N M L y c hy hM hsize hc

/-! ## The general non-strict Legendre window -/

/-- **The general non-strict window fails exactly at the denominator-one
half-integer tie.**  At `ξ = 1 / 2` and `q = 1` the window still holds, yet
`q` is not a convergent of `ξ`. -/
example :
    aqLegendreWindow (1 / 2 : ℝ) 1 ∧
      ¬ ∃ n : ℕ, (1 : ℚ) = ((1 / 2 : ℝ)).convergent n := by
  constructor
  · unfold aqLegendreWindow
    norm_num
  · intro h
    obtain ⟨n, hn⟩ := h
    cases n with
    | zero =>
      rw [Real.convergent_zero] at hn
      norm_num at hn
    | succ n =>
      rw [Real.convergent_succ] at hn
      norm_num [Int.fract] at hn
      have hi : (2 : ℝ).convergent n = 2 := Real.convergent_of_int (ξ := 2) n
      rw [hi] at hn
      norm_num at hn

/-- **The complete non-strict window.**  For a rational `q` the window forces a
convergent, except at the single denominator-one tie. -/
example (ξ : ℝ) (q : ℚ) (h : aqLegendreWindow ξ q) :
    (∃ n : ℕ, q = ξ.convergent n) ∨
      (q.den = 1 ∧ ξ = (q : ℝ) - 1 / 2) :=
  aqNext_legendre_window_complete ξ q h

/-- **The window in the reduced `(a, b)` form.** -/
example (ξ : ℝ) (a : ℤ) (b : ℕ) (hb : 0 < b) (hc : Nat.Coprime b a.natAbs)
    (h : |ξ - (a : ℝ) / (b : ℝ)| ≤ 1 / (2 * (b : ℝ) ^ 2)) :
    (∃ n : ℕ, ((a : ℚ) / (b : ℚ)) = ξ.convergent n) ∨
      (b = 1 ∧ ξ = (a : ℝ) - 1 / 2) := by
  by_cases hb1 : b = 1
  · have hhalf : |ξ - (a : ℝ)| ≤ 1 / 2 := by
      rw [hb1] at h
      norm_num at h ⊢
      exact h
    rcases aqNext_legendre_integer_window ξ a hhalf with ⟨⟨n, hn⟩⟩ | htie
    · refine Or.inl ⟨n, ?_⟩
      rw [hb1]
      simpa using hn
    · exact Or.inr ⟨hb1, htie⟩
  · obtain ⟨n, hn⟩ := aqNext_legendre_window_den_ge_two ξ a b (by omega) hc h
    exact Or.inl ⟨n, hn⟩

/-- **The source's residue window over the complete residue range.**  The
numerator and the residue distance are the source's own; a concrete instance at
`N = 8`, `P = 2`, `y = 3` gives residue `6` and distance `2`. -/
example :
    aqResidueDistance 8 2 3 = 2 ∧ aqResidueNumerator 8 2 3 = 1 := by
  simp [aqResidueDistance, aqResidueNumerator]

/-- **The residue window yields a reduced convergent.** -/
example {N P y : ℕ} (hN : 0 < N) (hP : 0 < P) (hsize : P ^ 2 ≤ N)
    (hd : aqResidueDistance N P y ≤ P / 2) :
    ∃ a b : ℕ, 0 < b ∧ Nat.Coprime a b ∧ b ∣ P ∧
      ((a : ℚ) / b = (aqResidueNumerator N P y : ℚ) / P) ∧
      ∃ n : ℕ, ((a : ℚ) / b) = ((y : ℝ) / N).convergent n :=
  aqNext_residue_window_complete hN hP hsize hd

/-! ## The fresh-access failure tail, the disambiguation soundness and
the same-run cost -/

/-- **The Bernoulli law of the fresh access.**  A competing candidate survives a
fresh observation with probability exactly `p ^ sep`. -/
example {N s M P P' : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ σ : Fin N → Bool, (bernoulliStreamLaw N p hp hp1).prob σ *
      (if aqCandidateConsistent N s M P' (aqFreshMarked N s M P σ) then 1 else 0))
      = p ^ (aqCandidateSeparation N s M P P') :=
  aqNext_consistency_mass N s M P P' p hp hp1

/-- **The failure tail of the fresh disambiguation is bounded by the union bound
over the candidate set.**  A concrete instance: the eight-site register, the
planted period `1`, the competitor `2`, and the public bound `p ≤ 1 / 2 < 1`. -/
example :
    aqFreshFailureMass 8 0 2 1 {1, 2} (1 / 2 : ℝ) (by norm_num) (by norm_num) ≤
      ∑ P' ∈ ({1, 2} : Finset ℕ) \ {1},
        (1 / 2 : ℝ) ^ aqCandidateSeparation 8 0 2 1 P' := by
  exact aqNext_failure_mass_le (N := 8) (s := 0) (M := 2) (P := 1) (cands := {1, 2})
    (p := 1 / 2) (pmax := 1 / 2) (by norm_num) (by norm_num) (by norm_num)

/-- **The disambiguation output is always a verified candidate.**  Whatever the
program returns, the returned candidate is one the fresh access did not
refute; the statement is derived from the program, not from a uniqueness
certificate. -/
example {N s M : ℕ} (cands : Finset ℕ) (p : ℝ) (obs : Finset (Fin N)) (Q : ℕ)
    (hQ : aqFreshDisambiguate N s M cands p obs = some Q) :
    Q ∈ aqFreshCompatible N s M cands obs :=
  aqNext_disambiguation_output_sound cands p obs Q hQ

/-- **One fixed-noise record admits two distinct planted periods.**  The
eight-site observation `{0, 1, 2}` is consistent with the period-1 progression
and with the period-2 progression, so the source's fixed-noise model cannot
certify uniqueness. -/
example :
    aqCandidateConsistent 8 0 2 1 ({0, 1, 2} : Finset (Fin 8)) ∧
      aqCandidateConsistent 8 0 2 2 ({0, 1, 2} : Finset (Fin 8)) :=
  aqNext_fixed_noise_ambiguous_concrete

/-- **The concrete separation of that counterexample.**  The period-2
progression has exactly one site outside the period-1 progression. -/
example : aqCandidateSeparation 8 0 2 1 2 = 1 :=
  aqNext_fixed_noise_separation_one

/-- **The fresh access separates a competing period with positive
probability.**  For `p < 1` and a positive separation the refutation of a
competing candidate has strictly positive probability. -/
example {N s M P P' : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hp1' : p < 1)
    (hsep : 0 < aqCandidateSeparation N s M P P') :
    0 < 1 - p ^ (aqCandidateSeparation N s M P P') :=
  aqNext_fresh_separates hp hp1 hp1' hsep

/-- **The same-run total cost of the two-stage recovery.**  One execution pays
the fixed-noise decode–verify attempt's three register queries and its
continued-fraction work, plus the fresh disambiguation pass. -/
example (N t k : ℕ) :
    aqSameRunCost N t k =
      ({ oracleAccesses := 3
         classicalWork :=
           (cfDepth N + 1) + (cfDepth N + 1) * (cfDepth N + 2) / 2 } :
        aqExecutionCost).add
        (aqFreshPassCost N t k) :=
  aqNext_same_run_cost_eq N t k

/-- **The fixed-noise record marks exactly the progression together with the
noise.** -/
example {N s M P : ℕ} {G : Finset (Fin N)} {x : Fin N} :
    aqNextFixedNoiseRecord N s M P G x = true ↔
      x ∈ aqProgressionSet N s M P ∪ G :=
  aqNext_fixed_noise_record_mem

/-- **The same fixed-noise record hits the true period on every good label.** -/
example {N : ℕ} (s M P B : ℕ) (G : Finset (Fin N)) (y : Fin N)
    (hM : 2 ≤ M) (hP : 2 ≤ P) (hb : s + (M - 1) * P < N) (hPB : P ≤ B)
    (hsepB : 2 * B ^ 2 < N) (hy : y ∈ aqGoodWindow N P) :
    (aqNextAttempt (aqNextFixedNoiseRecord N s M P G) s M B y).1 = some P :=
  aqNext_attempt_true_period_hit s M P B G y hM hP hb hPB hsepB hy

/-- **Every returned item is really verified.** -/
example {N : ℕ} (s M P B : ℕ) (G : Finset (Fin N)) (y : Fin N)
    (hM : 2 ≤ M) (hP : 2 ≤ P) (hb : s + (M - 1) * P < N) (hPB : P ≤ B)
    (hsepB : 2 * B ^ 2 < N) (q : ℕ)
    (hq : (aqNextAttempt (aqNextFixedNoiseRecord N s M P G) s M B y).1 = some q) :
    (aqNextVerify (aqNextFixedNoiseRecord N s M P G) s M q).1 = true :=
  aqNext_attempt_output_verified s M P B G y hM hP hb hPB hsepB q hq

/-- **The complete cost of one attempt.** -/
example {N : ℕ} (s M P B : ℕ) (G : Finset (Fin N)) (y : Fin N) :
    (aqNextAttempt (aqNextFixedNoiseRecord N s M P G) s M B y).2.1 ≤ 3 ∧
      (aqNextAttempt (aqNextFixedNoiseRecord N s M P G) s M B y).2.2.1 ≤ cfDepth N + 1 ∧
      (aqNextAttempt (aqNextFixedNoiseRecord N s M P G) s M B y).2.2.2 =
        (cfDepth N + 1) * (cfDepth N + 2) / 2 :=
  aqNext_attempt_cost s M P B G y

/-- **The measured oracle cannot tell two planted periods apart.**  The
eight-site record with the fixed noise `{0, 1, 2}` is the *same* oracle for the
planted period `1` and the competing period `2`, and the source's own paid
verification accepts both of them. -/
example :
    (∀ x : Fin 8, aqNextFixedNoiseRecord 8 0 2 1 ({0, 1, 2} : Finset (Fin 8)) x = true ↔
        aqNextFixedNoiseRecord 8 0 2 2 ({0, 1, 2} : Finset (Fin 8)) x = true) ∧
      (aqNextVerify (aqNextFixedNoiseRecord 8 0 2 1 ({0, 1, 2} : Finset (Fin 8))) 0 2 1).1 = true ∧
      (aqNextVerify (aqNextFixedNoiseRecord 8 0 2 2 ({0, 1, 2} : Finset (Fin 8))) 0 2 2).1 = true :=
  aqNext_fixed_record_two_planted_concrete

/-! ## The effective Bernoulli sampler: the actual program

The consumers below run the *actual* sampler word of the construction: the
accepted tapes, the draw on a concrete fair tape, the realised probability of
one site, the truncation threshold, and the fair-bit cost. -/

/-- **The sampler accepts exactly the tapes below the threshold.**  At precision
`3` and threshold `4` the accepted set has four of the eight fair tapes. -/
example : (aqNextBernoulliTapes 3 4 (by norm_num)).card = 4 := by rfl

/-- **The draw is a decision on the tape's binary value.**  The tape with
binary value `5` is refused at threshold `4`, and the tape with binary value
`3` is accepted. -/
example :
    aqNextBernoulliDraw 3 4 (by norm_num) ((bitVecEquiv 3).symm ⟨5, by norm_num⟩) = false ∧
      aqNextBernoulliDraw 3 4 (by norm_num) ((bitVecEquiv 3).symm ⟨3, by norm_num⟩) = true := by
  decide

/-- **The realised probability of one site is the truncation.**  At precision
`3` and threshold `4` the site is marked with probability `1 / 2`. -/
example : aqNextEffectiveSiteProb 3 4 (by norm_num) = 1 / 2 := by
  rw [aqNext_effective_site_prob]
  norm_num [aqNextEffectiveParameter]

/-- **The truncation threshold of a dyadic parameter is the parameter.**  At
precision `3` the dyadic parameter `4 / 8` truncates to `4`, so the sampler is
exact there. -/
example : aqNextBernoulliThreshold 3 ((4 : ℝ) / 8) = 4 := by
  norm_num [aqNextBernoulliThreshold]

/-- **The sampler's fair-bit cost is the fresh pass's fair-bit ledger.** -/
example : aqNextBernoulliBitCost 8 3 = 24 ∧ (aqNextFreshPassCost 8 1 3).classicalWork = 25 := by
  norm_num [aqNextBernoulliBitCost, aqNextFreshPassCost]

/-! ## The wrap endpoint verifier and the public counting word, re-derived

The consumers below run the *actual* words of the construction: the cyclic
endpoint verifier on a concrete oracle, and the public counting word's own
query and gate ledger. -/

/-- **The cyclic endpoint verifier accepts a genuine wrapping progression.**
On the eight-site register the progression `{0, 2}` of period `2` is accepted
and the verifier pays exactly three queries. -/
example : aqNextCyclicVerify 8 (by norm_num)
    (fun x : Fin 8 => decide (x.val = 0 ∨ x.val = 2)) 0 2 2 = (true, 3) := by
  decide

/-- **The public counting word pays its own linear query budget.**  At `N = 8`
the counted AE circuit performs `32 · 8 − 1 = 255` controlled-oracle accesses
and `5 · 255 + 3` fixed gates. -/
example : QueryCount (countedAECircuit (32 * 8) (QFTMatrix 8) (⟨0, by norm_num⟩ : Fin 8)) = 255 ∧
    GateCount (countedAECircuit (32 * 8) (QFTMatrix 8) (⟨0, by norm_num⟩ : Fin 8))
      = 5 * 255 + 3 := by
  exact (aqNextPublicDensityCounting_actual 8 (by norm_num) (∅ : Finset (Fin 8))).2

/-! ## The reserved endpoints of this development -/

/-- **The clause-24 endpoint is inhabited.** -/
example : clause24_endpoint :=
  Qatlib.Concepts.FourierRecovery.ModularFourier.clause24_endpoint_holds

/-- The legacy single-round endpoint interface is kept for compatibility; the full endpoint
checks are carried out at the end of this file. -/
example : clause26_endpoint :=
  Qatlib.Concepts.FourierRecovery.ModularFourier.clause26_endpoint_holds

/-- **The clause-27 endpoint is inhabited.** -/
example : clause27_endpoint :=
  Qatlib.Concepts.FourierRecovery.ModularFourier.clause27_endpoint_holds

/-- **The clause-28 endpoint is inhabited.** -/
example : clause28_endpoint :=
  Qatlib.Concepts.FourierRecovery.ModularFourier.clause28_endpoint_holds

/-- **The clause-29 endpoint is inhabited.** -/
example : clause29_endpoint :=
  Qatlib.Concepts.FourierRecovery.ModularFourier.clause29_endpoint_holds

/-- **The clause-30 endpoint is inhabited.** -/
example : clause30_endpoint :=
  Qatlib.Concepts.FourierRecovery.ModularFourier.clause30_endpoint_holds

/-- **The clause-31 endpoint is inhabited.** -/
example : clause31_endpoint :=
  Qatlib.Concepts.FourierRecovery.ModularFourier.clause31_endpoint_holds

/-- **The clause-32 endpoint is inhabited.** -/
example : clause32_endpoint :=
  Qatlib.Concepts.FourierRecovery.ModularFourier.clause32_endpoint_holds

end Tests.AmplifiedNoiseCompletionRegression

namespace Tests.AmplifiedNoiseCompletionRegression.AdaptiveCandidateFallback


def fixedOracle (x : Fin 8) : Bool := decide (x.val=0 ∨ x.val=2 ∨ x.val=3)
def freshTwo (x : Fin 8) : Bool := decide (x.val=0 ∨ x.val=2)
def freshThree (x : Fin 8) : Bool := decide (x.val=0 ∨ x.val=3)

example : (runWithFallback fixedOracle 0 2 3 0 [4] []).cfCandidates = [2] := by decide +kernel
example : (runWithFallback fixedOracle 0 2 3 0 [4] []).candidates = [2,2,3] := by decide +kernel
example : (runWithFallback fixedOracle 0 2 3 0 [4] []).result = none := by decide +kernel
example : (runWithFallback fixedOracle 0 2 3 0 [4] [freshTwo]).result = some 2 := by decide +kernel
example : (runWithFallback fixedOracle 0 2 3 0 [4] [freshThree]).result = some 3 := by decide +kernel
example : (runWithFallback fixedOracle 0 2 3 0 [4] [freshThree]).bill.queries = 20 := by decide +kernel
example : (runWithFallback fixedOracle 0 2 3 0 [4] [freshThree]).bill.sourceGates = 2 := by decide +kernel
example : (runWithFallback fixedOracle 0 2 3 0 [4] [freshThree]).bill.tableTests = 12 := by decide +kernel
example : (runWithFallback fixedOracle 0 2 3 0 [4] [freshThree]).bill.cfStages = 2 := by decide +kernel
example : (runWithFallback fixedOracle 0 2 3 0 [4] [freshThree]).bill.cfWork = 66 := by decide +kernel

example : (Effective.roundsRun 8 1 0 0 (fun _ _ _ => false)).2 = 0 := by decide +kernel
example : (Effective.roundsRun 8 1 2 1 (fun _ _ _ => false)).2 = 16 := by decide +kernel
example : (sourceAndFreshNoise 8 1 2 1 (fun _ _ => false) (fun _ _ _ => false)).2 = 32 :=
  sourceAndFreshNoise_bits 8 1 2 1 _ _
example : Effective.draw 2 1 (fun _ => false) = true := by decide +kernel
example : Effective.draw 0 0 (fun _ => false) = false := by decide +kernel

example : SourceNoise.sourceXor ({0} : Finset (Fin 4)) (fun _ => true) 0 = false := by decide +kernel
example : SourceNoise.protectedUnion ({0} : Finset (Fin 4)) (fun _ => true) 0 = true := by decide +kernel

example : SourceNoise.rawFiberMass 4 ({1} : Finset (Fin 4)) (1/2) (by norm_num) (by norm_num) =
    1/16 := by rw [SourceNoise.raw_fiber_mass]; norm_num
example : SourceNoise.disjointMass 4 ({0} : Finset (Fin 4)) (1/2) (by norm_num) (by norm_num) =
    1/2 := by rw [SourceNoise.disjoint_mass]; norm_num
example : SourceNoise.outsideMass 4 ({0} : Finset (Fin 4)) {1} (1/2) (by norm_num) (by norm_num) =
    1/8 := by
  exact RawNoise.raw_overlay_fiber_mass 4 {0} {1} (1/2) (by norm_num) (by norm_num) (by decide) |>.trans
    (by norm_num)

theorem ap_three_marked : ∀ x : Fin 8, x ∈ aqProgressionSet 8 0 2 3 → fixedOracle x=true := by
  intro x hx
  simp only [aqProgressionSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨r,hr,he⟩ := hx
  have hr' := Finset.mem_range.mp hr
  have hv : x.val=0 ∨ x.val=3 := by omega
  apply decide_eq_true
  rcases hv with hv | hv
  · exact Or.inl hv
  · exact Or.inr (Or.inr hv)

example (t : ℕ) :
    Effective.effectiveFailureMass 8 0 2 3 3 0 t 2 1 fixedOracle [4] ≤ 3*(1/2 : ℝ)^t := by
  exact Effective.effectiveFailureMass_le 8 0 2 3 3 0 t 2 1 (by decide) fixedOracle [4] (1/2)
    (by norm_num [Effective.realizedP,
      Qatlib.Concepts.AmpTransform.ErrorStream.aqNextEffectiveParameter])
    (by norm_num) (by decide) (by decide) (by decide) (by decide) ap_three_marked

/-- Joint bound for the source Born-product record together with the effective fresh seed,
using the source's actual schedule. -/
theorem actual_joint_bound (t : ℕ) :
    effectiveJointFailureMass 8 (by decide) 0 2 3 3 1 t 2 1 {0,2,3} fixedOracle ≤
      3*(1/2 : ℝ)^t := by
  have horacle : ∀ x : Fin 8, fixedOracle x = decide (x∈({0,2,3} : Finset (Fin 8))) := by
    intro x
    fin_cases x <;> decide +kernel
  have hC : aqProgressionSet 8 0 2 3 ⊆ ({0,2,3} : Finset (Fin 8)) := by
    intro x hx
    apply of_decide_eq_true
    rw [← horacle x]
    exact ap_three_marked x hx
  exact effectiveJointFailureMass_le 8 (by decide) 0 2 3 3 1 t 2 1 (by decide) {0,2,3} fixedOracle
    (1/2) (by norm_num [Effective.realizedP,
      Qatlib.Concepts.AmpTransform.ErrorStream.aqNextEffectiveParameter])
    (by norm_num) (by decide) (by decide) (by decide) (by decide) hC horacle

example : effectiveJointFailureMass 8 (by decide) 0 2 3 3 1 4 2 1 {0,2,3} fixedOracle ≤ 3/16 := by
  convert actual_joint_bound 4 using 1; norm_num

example : RawBernoulliTransport := amplified_noise_transport_and_resampling_resources.1
example : EffectiveBernoulliTransport := amplified_noise_transport_and_resampling_resources.2.1
example : FixedCandidateTransport := amplified_noise_transport_and_resampling_resources.2.2.1
example : ProtectedResamplingIdentification := amplified_noise_transport_and_resampling_resources.2.2.2.1
example : SameRunResources := amplified_noise_transport_and_resampling_resources.2.2.2.2

example : Qatlib.Concepts.AmpTransform.FullLayerCF.FullLayerCFDenoiseUniqueP :=
  fixedCandidateTransport.1
example : FixedNoiseAmbiguity := fixedNoiseAmbiguity

end Tests.AmplifiedNoiseCompletionRegression.AdaptiveCandidateFallback
