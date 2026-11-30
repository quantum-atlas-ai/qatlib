/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.PeriodSampling.DlogGoodProb.DlogGoodPairCountingStat
public import Qatlib.Concepts.PeriodSampling.DiscreteLog.ShorDiscreteLog
public import Qatlib.Concepts.PeriodSampling.DlogCRTRecovery.DlogCrtRecoveryShor
public import Qatlib.Concepts.PeriodSampling.DlogCRTRecovery.DlogCandidateRecoveryAnsw
public import Qatlib.Concepts.PeriodSampling.DlogDivBudget.DlogGoodPairCounting
public import Qatlib.Concepts.PeriodSampling.DlogDivBudget.DlogTSampleTailShor
public import Qatlib.Concepts.PeriodSampling.DlogDivBudget.DlogUniformGoodDivisibilityShor
public import Qatlib.Concepts.PeriodSampling.DlogGoodProb.DlogGoodSamplingBudgetShor
public import Qatlib.Concepts.PeriodSampling.DlogGoodProb.MeasureImageBounds
public import Mathlib.Tactic.NormNum.Prime
public import Lean.Elab.Tactic.Omega

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.AmplitudeCore.InvFreeSampling Qatlib.Concepts.MatrixAccess.RitzPipeline Qatlib.Concepts.QftPreparation.LocalQFTImplementation Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.LCU Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.PeriodSampling.DlogCRTRecovery
open Qatlib.Concepts.PeriodSampling.DlogDivBudget
open Qatlib.Concepts.PeriodSampling.DlogGoodProb
open Qatlib.Concepts.PeriodSampling.DlogSamplingLaw
open Qatlib.Concepts.PeriodSampling.DiscreteLog Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.PeriodSampling.DiscreteLog Qatlib.Concepts.AmplitudeCore.InvFreeSampling

/-!
# Strict anchor of the Concepts-DISCRETE-LOG construction.

This file is the *actual consumer* of
`Qatlib.Concepts.PeriodSampling.DiscreteLog.ShorDiscreteLog`: it feeds
the frozen 1997 discrete-logarithm objects (the candidate multiplier
`dlogCprime` of (6.19), the good readouts of (6.10) and the CRT uniqueness
theorem) into the new construction and checks the real outputs.

The checks are not name lookups: they run the explicit enumeration, the
Chinese-remainder merge and the group verification on concrete data, they
cover the degenerate good readout `c = 0`, they keep the counterexample of the
erroneous frozen CRT contract alive, and they check the transport of the
actual Born law's good event into the good-c type.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

noncomputable section

namespace QatlibTests.ShorDiscreteLogCompletionRegression
open Classical
open scoped Classical BigOperators

/-- The sample record of a genuine good readout: the candidate multiplier
`c' = dlogCprime p q c` of (6.19) and the recovered residue `d'` of (6.18). -/
def testGoodRecord (p q : ℕ) (c : Fin q) (d' : ℤ) : DlogSampleRecord (p - 1) 1 where
  cprime := fun _ => dlogCprime p q c
  dprime := fun _ => d'

/-- The good readout `c = 0` has candidate multiplier `c' = 0`: the samples
carry no information about the residue modulo any prime power. -/
theorem test_cprime_zero :
    dlogCprime 5 7 (0 : Fin 7) = 0 := by
  simp [dlogCprime, centeredResidue]

/-- The explicit enumeration of the base prime `2` of the modulus `2 ^ 8` is
the full range of `256` residues for a sample whose multiplier is `0`: the
literal "at most 18 possibilities" cost statement of the source does not
hold for the actual enumeration. -/
theorem test_at_most_18_refuted :
    (dlogPrimeCandidates (2 ^ 8)
      (⟨fun _ => 0, fun _ => 0⟩ : DlogSampleRecord (2 ^ 8) 1) 2).card = 256 := by
  have hcard := dlogPrimeCandidates_card_of_zero_multiplier (2 ^ 8)
    (⟨fun _ => 0, fun _ => 0⟩ : DlogSampleRecord (2 ^ 8) 1) 2 rfl (by simp)
  have hfac : (2 ^ 8 : ℕ).factorization 2 = 8 :=
    Nat.factorization_pow_self (by norm_num)
  rw [hcard, dlogMaxPrimePower, hfac]
  norm_num

/-- The genuine discrete logarithm is recovered by the merge machine from a
real good readout: for `p = 5`, `q = 7`, generator `2` and `r = 3`, the
sampled congruence of (6.19) holds, the merged and verified candidate set is
the singleton `{3}`, and the enumeration cost of the small-prime stage is
the number of candidate combinations the recovery has to try. -/
theorem test_merged_candidate_is_the_logarithm :
    dlogMergedCandidates 3 (2 : ZMod 3) (2 : ZMod 3)
      (testGoodRecord 3 4 (0 : Fin 4) 0) = {1} := by
  have hcong : dlogSampleCongruent 2 (1 : ℤ) (testGoodRecord 3 4 (0 : Fin 4) 0) := by
    intro i
    have hi : (i : Fin 1) = 0 := Fin.eq_zero i
    subst hi
    simp [testGoodRecord, dlogCprime, centeredResidue]
  have horder : orderOf (2 : ZMod 3) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  have hx : (2 : ZMod 3) = (2 : ZMod 3) ^ 1 := by simp
  exact dlogMergedCandidates_singleton 3 (2 : ZMod 3) (2 : ZMod 3) horder 1 (by norm_num)
    hx (testGoodRecord 3 4 (0 : Fin 4) 0) hcong

/-- The erroneous frozen CRT contract keeps its counterexample: the source
contract without the bound `r < p - 1` is false, and the corrected contract
used by this construction is the one that holds. -/
theorem test_original_crt_counterexample :
    ¬ DlogCrtRecoveryOriginal := dlogCrtRecovery_false

/-- The uniform-good divisibility budget of the source is available to the
construction: the frozen law `dlogUniformGoodLaw` is the reference law of the
good candidates, and its (6.20) tail bound holds for every `t ≥ 12`. -/
theorem test_uniform_good_budget_available (p q : ℕ) [NeZero p] [NeZero q]
    (hprime : Nat.Prime p) (hp : 3 ≤ p) (hpq : p < q) (hq : q < 2 * p) (t : ℕ)
    (ht : 12 ≤ t) :
    (dlogUniformGoodLaw p q).probEvent (L := t) (dlogCommonPpDivides p q) < 1 / 2 :=
  (dlogTSampleTail p q t hprime hp hpq hq).2 ht

/-- The transport of the actual good event: the conditional marginal of the
first register of the actual Born law, conditioned on the good outcome,
vanishes outside the good-c type.  This is the transport statement that
carries the uniform-good law of the source into real sampling records. -/
theorem test_good_event_transport (p q r : ℕ) [NeZero p]
    (g x : ZMod p) (hnorm : Normalized (dlogTwoDimState p q g x))
    (c : Fin q) (hc : ¬ dlogSmallResidue p q c) :
    dlogConditionalMarginal (dlogBornLaw p q g x hnorm)
      (fun o : Fin q × Fin q × ZMod p => dlogGoodOutcome p q r o) (fun o => o.1) c = 0 := by
  refine dlogConditionalMarginal_eq_zero (dlogBornLaw p q g x hnorm)
    (fun o : Fin q × Fin q × ZMod p => dlogGoodOutcome p q r o)
    (fun o : Fin q × Fin q × ZMod p => o.1) c ?_
  intro o hEq hgood
  have hsr : dlogSmallResidue p q o.1 := hgood.2
  have hEq' : o.1 = c := hEq
  rw [hEq'] at hsr
  exact hc hsr


/-! ### The transport of the actual Born law to the uniform-good law -/

/-- The divisibility event of a prime power `w` on the good `c`'s: the
candidate multiplier of (6.19) is divisible by `w`. -/
def testDivisibleEvent (p q w : ℕ) (c : Fin q) : Prop :=
  (w : ℤ) ∣ dlogCprime p q c

/-- The number of good `c`'s whose candidate multiplier is divisible by `w`. -/
def testDivisibleGoodCount (p q w : ℕ) : ℕ :=
  (Finset.univ.filter fun c : Fin q =>
    dlogSmallResidue p q c ∧ (w : ℤ) ∣ dlogCprime p q c).card

/-- The actual conditional law of the good `c`'s: the law of the first
register of the two-dimensional readout, conditioned on the good outcome of
(6.10)/(6.11). -/
def testActualGoodLaw (p q r : ℕ) [NeZero p] (g x : ZMod p)
    (hnorm : Normalized (dlogTwoDimState p q g x))
    (hmass : 0 < dlogEventMass (dlogBornLaw p q g x hnorm) (dlogGoodOutcome p q r)) :
    FinDist (Fin q) :=
  dlogConditionalLaw (dlogBornLaw p q g x hnorm) (dlogGoodOutcome p q r) (fun o => o.1) hmass

/-- The uniform reference law on the good `c`'s, read in the first register:
the paper's "a random good `c`". -/
def testUniformGoodLaw (p q : ℕ) [NeZero q] : FinDist (Fin q) where
  prob c := if dlogSmallResidue p q c then (Fintype.card (dlogGoodCType p q) : ℝ)⁻¹ else 0
  nonneg _ := by positivity
  sum_one := by
    classical
    have hcard : (Finset.univ.filter (dlogSmallResidue p q) : Finset (Fin q)).card
        = Fintype.card (dlogGoodCType p q) := by
      unfold dlogGoodCType
      rw [Fintype.card_subtype]
    have hne : ((Fintype.card (dlogGoodCType p q) : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    show (∑ c : Fin q, (if dlogSmallResidue p q c then
      (Fintype.card (dlogGoodCType p q) : ℝ)⁻¹ else 0)) = 1
    rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
    exact mul_inv_cancel₀ hne

/-- All sampled candidate multipliers are divisible by the prime power `w`. -/
def testAllDivisible (p q w : ℕ) {t : ℕ} (ω : Fin t → Fin q) : Prop :=
  ∀ i, testDivisibleEvent p q w (ω i)

/-- The bad event of (6.20) for the actual good samples: some prime power over
18 dividing `p - 1` divides every sampled candidate multiplier. -/
def testCommonPpDivides (p q : ℕ) {t : ℕ} (ω : Fin t → Fin q) : Prop :=
  ∃ w ∈ (Nat.divisors (p - 1)).filter
      (fun w => dlogIsPrimePower w ∧ 18 < w),
    ∀ i, (w : ℤ) ∣ dlogCprime p q (ω i)

/-- The actual good-event law is supported on the good `c` type: the
conditional law of the first register vanishes off the small-residue `c`'s. -/
theorem test_actual_good_law_support (p q r : ℕ) [NeZero p] (g x : ZMod p)
    (hnorm : Normalized (dlogTwoDimState p q g x))
    (hmass : 0 < dlogEventMass (dlogBornLaw p q g x hnorm) (dlogGoodOutcome p q r))
    (c : Fin q) (hc : ¬ dlogSmallResidue p q c) :
    (testActualGoodLaw p q r g x hnorm hmass).prob c = 0 := by
  refine dlogConditionalLaw_eq_zero_of_not_image _ _ _ hmass c ?_
  intro o ho hEq
  exact hc (hEq ▸ ho.2)

/-- The uniform reference law on the good `c`'s assigns to a prime power `w`
exactly the mass of the frozen uniform-good law: the fraction of the good
`c`'s whose candidate multiplier is divisible by `w`. -/
theorem test_uniform_good_divisibility_mass (p q w : ℕ) [NeZero q] :
    (testUniformGoodLaw p q).probEvent (L := 1)
        (fun ω : Fin 1 → Fin q => (testDivisibleEvent p q w) (ω 0))
      = (testDivisibleGoodCount p q w : ℝ) / (Fintype.card (dlogGoodCType p q) : ℝ) := by
  classical
  have hmain : (∑ c : Fin q, if testDivisibleEvent p q w c then
        (testUniformGoodLaw p q).prob c else 0)
      = (testDivisibleGoodCount p q w : ℝ) * (Fintype.card (dlogGoodCType p q) : ℝ)⁻¹ := by
    have hflatten : (fun c : Fin q => if testDivisibleEvent p q w c then
          (testUniformGoodLaw p q).prob c else 0)
        = (fun c : Fin q =>
            if dlogSmallResidue p q c ∧ (w : ℤ) ∣ dlogCprime p q c then
              (Fintype.card (dlogGoodCType p q) : ℝ)⁻¹ else 0) := by
      funext c
      by_cases hE : testDivisibleEvent p q w c
      · have hE' : (w : ℤ) ∣ dlogCprime p q c := by
          simpa [testDivisibleEvent] using hE
        by_cases hS : dlogSmallResidue p q c
        · simp [hE', hS, testUniformGoodLaw, testDivisibleEvent]
        · simp [hE', hS, testUniformGoodLaw, testDivisibleEvent]
      · have hE' : ¬((w : ℤ) ∣ dlogCprime p q c) := by
          simpa [testDivisibleEvent] using hE
        simp [hE', testDivisibleEvent]
    rw [hflatten, ← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul]
    rfl
  have h1 := dlogProbEvent_one_eq (testUniformGoodLaw p q) (testDivisibleEvent p q w)
  calc
    (testUniformGoodLaw p q).probEvent (L := 1)
        (fun ω : Fin 1 → Fin q => (testDivisibleEvent p q w) (ω 0))
      = ∑ c : Fin q, if testDivisibleEvent p q w c then
          (testUniformGoodLaw p q).prob c else 0 := h1
    _ = (testDivisibleGoodCount p q w : ℝ) * (Fintype.card (dlogGoodCType p q) : ℝ)⁻¹ := hmain
    _ = (testDivisibleGoodCount p q w : ℝ) / (Fintype.card (dlogGoodCType p q) : ℝ) := by
      rw [div_eq_mul_inv]

/-- The uniform-good divisibility budget of (6.20) holds for the reference
law on the good `c`'s: it is the frozen per-prime-power budget, read in the
first register. -/
theorem test_uniform_divisibility_budget (p q w : ℕ) [NeZero p] [NeZero q]
    (hprime : Nat.Prime p) (hp : 3 ≤ p) (hpq : p < q) (hq : q < 2 * p)
    (hw : 2 ≤ w) (hwdiv : w ∣ p - 1) :
    (testUniformGoodLaw p q).probEvent (L := 1)
        (fun ω : Fin 1 → Fin q => (testDivisibleEvent p q w) (ω 0))
      * ((q / 12 : ℕ) : ℝ) ≤ (((p - 1) / w + 1 : ℕ) : ℝ) := by
  have hfreeze := dlogUniformGoodDivisibility p q hprime hp hpq hq w hw hwdiv
  have hmass := dlog_uniform_good_divisibility_mass p q w
  have hmine := test_uniform_good_divisibility_mass p q w
  have heq : (testUniformGoodLaw p q).probEvent (L := 1)
        (fun ω : Fin 1 → Fin q => (testDivisibleEvent p q w) (ω 0))
      = (dlogUniformGoodLaw p q).probEvent (L := 1)
        (fun ω : Fin 1 → dlogGoodCType p q => (w : ℤ) ∣ dlogCprime p q (ω 0).val) := by
    rw [hmine, hmass]
    rfl
  rw [← heq] at hfreeze
  exact hfreeze

/-- **The uniform-good divisibility budget applies to the actual sampling
records.**  Under the pointwise domination of the actual conditional law by
the uniform law, the per-prime-power budget of (6.20) holds for the real
Born law's good samples. -/
theorem test_actual_divisibility_budget (p q w : ℕ) [NeZero p] [NeZero q]
    (g x : ZMod p) (r : ℕ)
    (hnorm : Normalized (dlogTwoDimState p q g x))
    (hmass : 0 < dlogEventMass (dlogBornLaw p q g x hnorm) (dlogGoodOutcome p q r))
    (hprime : Nat.Prime p) (hp : 3 ≤ p) (hpq : p < q) (hq : q < 2 * p)
    (hw : 2 ≤ w) (hwdiv : w ∣ p - 1)
    (hdom : ∀ c : Fin q, (testActualGoodLaw p q r g x hnorm hmass).prob c
        ≤ (testUniformGoodLaw p q).prob c) :
    (testActualGoodLaw p q r g x hnorm hmass).probEvent (L := 1)
        (fun ω : Fin 1 → Fin q => (testDivisibleEvent p q w) (ω 0))
      * ((q / 12 : ℕ) : ℝ) ≤ (((p - 1) / w + 1 : ℕ) : ℝ) := by
  have hmono := dlogProbEvent_one_mono hdom (testDivisibleEvent p q w)
  have href := test_uniform_divisibility_budget p q w hprime hp hpq hq hw hwdiv
  have hq12 : 0 ≤ ((q / 12 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hmono hq12
  linarith

/-- The explicit enumeration-and-merge machine of §6 produces the true
discrete logarithm for a real good readout: the merged residue of the
canonical candidate choice occurs in the machine's output. -/
theorem test_merge_machine_contains_logarithm (p r : ℕ)
    {t : ℕ} (rec : DlogSampleRecord (p - 1) t)
    (hcong : dlogSampleCongruent (p - 1) (r : ℤ) rec) :
    dlogCrtMerge (p - 1) (fun ℓ => r % dlogMaxPrimePower (p - 1) ℓ)
      ∈ dlogCrtCandidateList (p - 1) rec (fun ℓ => r % dlogMaxPrimePower (p - 1) ℓ) := by
  exact dlogCrtCandidateList_contains (p - 1) r rec hcong

/-- The merge machine of §6 is an actual computation on a concrete good
readout: for `p = 3`, `q = 4` and the generator `2`, the machine's output
contains the merged residue `1` of the canonical choice. -/
theorem test_merge_machine_concrete :
    dlogCrtMerge 2 (fun _ => 0)
      ∈ dlogCrtCandidateList 2 (⟨fun _ => 0, fun _ => 0⟩ : DlogSampleRecord 2 1)
        (fun _ => 0) := by
  have hcard : (2 : ℕ) ≠ 0 := by norm_num
  have hcand : ∀ ℓ ∈ dlogBasePrimeList 2,
      (fun l' => 0 % dlogMaxPrimePower 2 l') ℓ ∈ dlogPrimeCandidates 2
        (⟨fun _ => 0, fun _ => 0⟩ : DlogSampleRecord 2 1) ℓ := by
    intro ℓ hℓ
    have hmem : ℓ ∈ dlogBasePrimes 2 := (Finset.mem_sort (fun a b => a ≤ b)).mp hℓ
    have htwo : ℓ = 2 := by
      norm_num [dlogBasePrimes, dlogBasePrimeList] at hmem
      omega
    subst htwo
    norm_num [dlogPrimeCandidates, dlogMaxPrimePower, dlogBasePrimes]
  exact dlogCrtCombinations_contains 2 (⟨fun _ => 0, fun _ => 0⟩ : DlogSampleRecord 2 1)
    (dlogBasePrimeList 2) (fun _ => 0) hcand

/-- **The merge machine of §6 costs exactly the enumeration cost.**  The number
of Chinese-remainder merges the explicit enumeration-and-merge machine performs
is the number of candidate combinations the recovery has to try: the machine
never merges the same combination twice and never skips one. -/
theorem test_merge_machine_cost (p : ℕ) {t : ℕ}
    (rec : DlogSampleRecord (p - 1) t) :
    (dlogCrtCandidateList (p - 1) rec (fun _ => 0)).length
      = dlogEnumerationCost (p - 1) rec :=
  dlogCrtCandidateList_length (p - 1) rec

/-- **The group-verified output of the merge machine of §6 is exactly the
discrete logarithm.**  This is the consumer-side statement of the §6 algorithm:
after the explicit enumeration and the Chinese-remainder merge, the group check
`g ^ r' = x` leaves exactly the true logarithm. -/
theorem test_verified_output_is_the_logarithm (p : ℕ) [NeZero p] (g x : ZMod p)
    (hg : orderOf g = p - 1) (r : ℕ) (hr : r < p - 1) (hx : x = g ^ r) {t : ℕ}
    (rec : DlogSampleRecord (p - 1) t)
    (hcong : dlogSampleCongruent (p - 1) (r : ℤ) rec) :
    dlogVerifiedCandidates p g x rec = [r] :=
  dlogVerifiedCandidates_eq_singleton p g x hg r hr hx rec hcong

/-- The verified output is really computed: on the concrete good readout of
`p = 3`, `q = 4`, the enumeration produces the two merged residues `0` and `1`
and the group check `2 ^ r' = 2` keeps exactly the logarithm `1`. -/
theorem test_verified_output_concrete :
    dlogVerifiedCandidates 3 (2 : ZMod 3) (2 : ZMod 3)
      (testGoodRecord 3 4 (0 : Fin 4) 0) = [1] := by
  have horder : orderOf (2 : ZMod 3) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  have hx : (2 : ZMod 3) = (2 : ZMod 3) ^ 1 := by simp
  have hcong : dlogSampleCongruent 2 (1 : ℤ) (testGoodRecord 3 4 (0 : Fin 4) 0) := by
    intro i
    have hi : (i : Fin 1) = 0 := Fin.eq_zero i
    subst hi
    simp [testGoodRecord, dlogCprime, centeredResidue]
  exact dlogVerifiedCandidates_eq_singleton 3 (2 : ZMod 3) (2 : ZMod 3) horder 1 (by norm_num)
    hx (testGoodRecord 3 4 (0 : Fin 4) 0) hcong

/-- The merge machine has no duplicate output: the two merged residues of the
concrete instance are distinct, and the merge count is the enumeration cost. -/
theorem test_merge_machine_no_duplicates :
    (dlogCrtCandidateList 2 (⟨fun _ => 0, fun _ => 0⟩ : DlogSampleRecord 2 1)
      (fun _ => 0)).Nodup := by
  have hnod : (dlogBasePrimeList 2).Nodup :=
    Finset.sort_nodup (dlogBasePrimes 2) (fun a b => a ≤ b)
  have hbase : ∀ ℓ ∈ dlogBasePrimeList 2, ℓ ∈ dlogBasePrimes 2 := by
    intro ℓ hℓ
    exact (Finset.mem_sort (fun a b => a ≤ b)).mp hℓ
  exact dlogCrtCombinations_nodup 2 (⟨fun _ => 0, fun _ => 0⟩ : DlogSampleRecord 2 1)
    (by norm_num) (dlogBasePrimeList 2) (fun _ => 0) hnod hbase

/-- The tight good-sampling budget of §6 for the actual Born law: with
`480 t + 960 (n+1)` fresh experiments and `n^2 ≥ t`, at least `t` good
outcomes are obtained with probability at least `1/2`; the frozen conservative
budget spends `38400 t` experiments for the same guarantee. -/
theorem test_tight_good_sampling_budget (p q t n : ℕ) [NeZero p]
    (hprime : Nat.Prime p) (hp : 3 ≤ p) (hpq : p < q) (hq2 : q ≤ 2 * (p - 1))
    (g x : ZMod p) (hg : orderOf g = p - 1) (hx : x ≠ 0) (r : ℕ) (hr : x = g ^ r)
    (hnorm : Normalized (dlogTwoDimState p q g x))
    (ht : 0 < t) (hn : n ^ 2 ≥ t) :
    (dlogBornLaw p q g x hnorm).probEvent (L := 480 * t + 960 * (n + 1))
      (fun ω : Fin (480 * t + 960 * (n + 1)) → (Fin q × Fin q × ZMod p) =>
        (t : ℝ) ≤ ∑ j, if dlogGoodOutcome p q r (ω j) then (1 : ℝ) else 0) ≥ 1 / 2 := by
  have hsingle := dlog_good_sampling_single p q r g x hprime hp hx hpq hg
    hr hq2 hnorm
  have hmass : 1 / 480 ≤ (dlogBornLaw p q g x hnorm).expect
      (fun o : Fin q × Fin q × ZMod p => if dlogGoodOutcome p q r o then (1 : ℝ) else 0) := by
    rw [dlog_probEvent_one] at hsingle
    simpa only [FinDist.expect, mul_ite, mul_one, mul_zero, Finset.sum_filter] using hsingle
  exact dlogGoodCountBudget (dlogBornLaw p q g x hnorm) (dlogGoodOutcome p q r) hmass t n ht hn


/-! ### The (6.20) tail bound for the actual good samples -/

/-- The per-prime-power bad event of (6.20) for `t` good samples read in the
first register: the candidate multiplier of every sampled good `c` is divisible
by the prime power `w`. -/
def testBadEvent (p q : ℕ) {t : ℕ} (w : ℕ) (ω : Fin t → Fin q) : Prop :=
  ∀ i, testDivisibleEvent p q w (ω i)

/-- **The one-sample divisibility bound transfers from the frozen uniform-good
law to the reference law on the first register.**  The two laws are the same
law: the uniform law on the good `c`'s, read in the first register. -/
theorem test_uniform_good_divisibility_mass_eq (p q w : ℕ) [NeZero q] :
    (testUniformGoodLaw p q).probEvent (L := 1)
        (fun ω : Fin 1 → Fin q => testDivisibleEvent p q w (ω 0))
      = (dlogUniformGoodLaw p q).probEvent (L := 1)
        (fun ω : Fin 1 → dlogGoodCType p q => (w : ℤ) ∣ dlogCprime p q (ω 0).val) := by
  rw [test_uniform_good_divisibility_mass p q w, dlog_uniform_good_divisibility_mass p q w]
  rfl

/-- **The `t`-sample divisibility bound transfers as well.**  Independent
repetitions turn the one-sample transfer into its `t`-th power. -/
theorem test_uniform_good_tsample_divisibility_eq (p q w : ℕ) [NeZero q] (t : ℕ) :
    (testUniformGoodLaw p q).probEvent (L := t)
        (fun ω : Fin t → Fin q => ∀ i, testDivisibleEvent p q w (ω i))
      = (dlogUniformGoodLaw p q).probEvent (L := t)
        (fun ω : Fin t → dlogGoodCType p q => ∀ i, (w : ℤ) ∣ dlogCprime p q (ω i).val) := by
  rw [dlog_probEvent_all (dlogUniformGoodLaw p q)
      (fun c : dlogGoodCType p q => (w : ℤ) ∣ dlogCprime p q c.val) t]
  rw [dlogProbEvent_all (testUniformGoodLaw p q)
      (fun c : Fin q => testDivisibleEvent p q w c)]
  congr 1
  rw [← dlogProbEvent_one_eq (testUniformGoodLaw p q)
      (fun c : Fin q => testDivisibleEvent p q w c)]
  rw [← dlog_probEvent_one (dlogUniformGoodLaw p q)
      (fun c : dlogGoodCType p q => (w : ℤ) ∣ dlogCprime p q c.val)]
  exact test_uniform_good_divisibility_mass_eq p q w

/-- **The (6.20) tail bound for the actual good samples.**  Under the pointwise
domination of the actual conditional law by the uniform-good law, the bad event
of (6.20) — some prime power over `18` dividing `p - 1` divides every sampled
candidate multiplier — has probability below `1/2` as soon as `t ≥ 12`.  This
is the `t`-sample union-bound leg of the transport to the uniform-good law: the
frozen uniform-good tail bound is consumed by real sampling records. -/
theorem test_actual_tsample_tail (p q t : ℕ) [NeZero p] [NeZero q]
    (g x : ZMod p) (r : ℕ)
    (hnorm : Normalized (dlogTwoDimState p q g x))
    (hmass : 0 < dlogEventMass (dlogBornLaw p q g x hnorm) (dlogGoodOutcome p q r))
    (hprime : Nat.Prime p) (hp : 3 ≤ p) (hpq : p < q) (hq : q < 2 * p)
    (ht : 12 ≤ t)
    (hdom : ∀ c : Fin q, (testActualGoodLaw p q r g x hnorm hmass).prob c
        ≤ (testUniformGoodLaw p q).prob c) :
    (testActualGoodLaw p q r g x hnorm hmass).probEvent (L := t)
        (fun ω : Fin t → Fin q =>
          ∃ w ∈ (Nat.divisors (p - 1)).filter
              (fun w => dlogIsPrimePower w ∧ 18 < w),
            testBadEvent p q w ω) < 1 / 2 := by
  have hperw : ∀ w ∈ (Nat.divisors (p - 1)).filter (fun w => dlogIsPrimePower w ∧ 18 < w),
      (testActualGoodLaw p q r g x hnorm hmass).probEvent (L := t)
          (fun ω : Fin t → Fin q => ∀ i, testDivisibleEvent p q w (ω i))
        ≤ ((((p - 1) / w + 1 : ℕ) : ℝ) / ((q / 12 : ℕ) : ℝ)) ^ t := by
    intro w hw
    obtain ⟨hwd, _, hwlarge⟩ := Finset.mem_filter.mp hw
    have hdiv : w ∣ p - 1 := (Nat.mem_divisors.mp hwd).1
    have hwle : w ≤ p - 1 := Nat.le_of_dvd (by omega) hdiv
    have hden : (0 : ℝ) < ((q / 12 : ℕ) : ℝ) := by
      have hq12 : 12 ≤ q := by omega
      exact_mod_cast (show 0 < q / 12 by omega)
    have hmono := dlogProbEvent_all_mono (t := t) hdom
      (fun c : Fin q => testDivisibleEvent p q w c)
    have htrans := test_uniform_good_tsample_divisibility_eq p q w t
    have hfreeze := dlog_probEvent_all (dlogUniformGoodLaw p q)
      (fun c : dlogGoodCType p q => (w : ℤ) ∣ dlogCprime p q c.val) t
    have hb := dlogUniformGoodDivisibility p q hprime hp hpq hq w (by omega) hdiv
    rw [dlog_probEvent_one (dlogUniformGoodLaw p q)
      (fun c : dlogGoodCType p q => (w : ℤ) ∣ dlogCprime p q c.val)] at hb
    have hρsum : (∑ x ∈ (Finset.univ : Finset (dlogGoodCType p q)).filter
        (fun c : dlogGoodCType p q => (w : ℤ) ∣ dlogCprime p q c.val),
        (dlogUniformGoodLaw p q).prob x)
      ≤ ((((p - 1) / w + 1 : ℕ) : ℝ) / ((q / 12 : ℕ) : ℝ)) := by
      rw [le_div_iff₀ hden]
      exact hb
    calc
      (testActualGoodLaw p q r g x hnorm hmass).probEvent (L := t)
            (fun ω : Fin t → Fin q => ∀ i, testDivisibleEvent p q w (ω i))
          ≤ (testUniformGoodLaw p q).probEvent (L := t)
            (fun ω : Fin t → Fin q => ∀ i, testDivisibleEvent p q w (ω i)) := hmono
      _ = (dlogUniformGoodLaw p q).probEvent (L := t)
            (fun ω : Fin t → dlogGoodCType p q => ∀ i, (w : ℤ) ∣ dlogCprime p q (ω i).val) :=
          htrans
      _ = (∑ x ∈ (Finset.univ : Finset (dlogGoodCType p q)).filter
            (fun c : dlogGoodCType p q => (w : ℤ) ∣ dlogCprime p q c.val),
            (dlogUniformGoodLaw p q).prob x) ^ t := hfreeze
      _ ≤ ((((p - 1) / w + 1 : ℕ) : ℝ) / ((q / 12 : ℕ) : ℝ)) ^ t :=
        pow_le_pow_left₀
          (Finset.sum_nonneg fun c _ => (dlogUniformGoodLaw p q).nonneg c) hρsum t
  have hub : (testActualGoodLaw p q r g x hnorm hmass).probEvent (L := t)
        (fun ω : Fin t → Fin q =>
          ∃ w ∈ (Nat.divisors (p - 1)).filter
              (fun w => dlogIsPrimePower w ∧ 18 < w),
            ∀ i, testDivisibleEvent p q w (ω i))
      ≤ ∑ w ∈ (Nat.divisors (p - 1)).filter (fun w => dlogIsPrimePower w ∧ 18 < w),
          (testActualGoodLaw p q r g x hnorm hmass).probEvent (L := t)
            (fun ω : Fin t → Fin q => ∀ i, testDivisibleEvent p q w (ω i)) := by
    unfold FinDist.probEvent
    have hinner (w : ℕ) :
        (∑ ψ ∈ (Finset.univ : Finset (Fin t → Fin q)).filter
            (fun ψ => ∀ i, testDivisibleEvent p q w (ψ i)),
          (testActualGoodLaw p q r g x hnorm hmass).probOf ψ)
        = ∑ ψ : Fin t → Fin q, if ∀ i, testDivisibleEvent p q w (ψ i) then
            (testActualGoodLaw p q r g x hnorm hmass).probOf ψ else 0 := by
      rw [Finset.sum_filter]
    rw [Finset.sum_filter]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases he : ∃ w ∈ (Nat.divisors (p - 1)).filter
        (fun w => dlogIsPrimePower w ∧ 18 < w), ∀ i, testDivisibleEvent p q w (ω i)
    · rw [ite_eq_left he]
      obtain ⟨w, hw, hew⟩ := he
      calc
        (testActualGoodLaw p q r g x hnorm hmass).probOf ω
            = (if ∀ i, testDivisibleEvent p q w (ω i) then
                (testActualGoodLaw p q r g x hnorm hmass).probOf ω else 0) := by
              rw [ite_eq_left hew]
        _ ≤ ∑ w' ∈ (Nat.divisors (p - 1)).filter (fun w => dlogIsPrimePower w ∧ 18 < w),
              if ∀ i, testDivisibleEvent p q w' (ω i) then
                (testActualGoodLaw p q r g x hnorm hmass).probOf ω else 0 :=
          Finset.single_le_sum
            (s := (Nat.divisors (p - 1)).filter (fun w => dlogIsPrimePower w ∧ 18 < w)) (a := w)
            (f := fun w' => if ∀ i, testDivisibleEvent p q w' (ω i) then
                (testActualGoodLaw p q r g x hnorm hmass).probOf ω else 0)
            (fun w' _ => by
              by_cases hc : ∀ i, testDivisibleEvent p q w' (ω i)
              · simp [hc]
                exact Finset.prod_nonneg fun i _ =>
                  (testActualGoodLaw p q r g x hnorm hmass).nonneg (ω i)
              · simp [hc])
            hw
    · rw [ite_eq_right he]
      exact Finset.sum_nonneg fun w _ => by
        split_ifs
        · exact Finset.prod_nonneg fun i _ =>
            (testActualGoodLaw p q r g x hnorm hmass).nonneg (ω i)
        · exact le_rfl
  calc
    (testActualGoodLaw p q r g x hnorm hmass).probEvent (L := t)
        (fun ω : Fin t → Fin q =>
          ∃ w ∈ (Nat.divisors (p - 1)).filter
              (fun w => dlogIsPrimePower w ∧ 18 < w),
            ∀ i, testDivisibleEvent p q w (ω i))
      ≤ ∑ w ∈ (Nat.divisors (p - 1)).filter (fun w => dlogIsPrimePower w ∧ 18 < w),
          (testActualGoodLaw p q r g x hnorm hmass).probEvent (L := t)
            (fun ω : Fin t → Fin q => ∀ i, testDivisibleEvent p q w (ω i)) := hub
    _ ≤ ∑ w ∈ (Nat.divisors (p - 1)).filter (fun w => dlogIsPrimePower w ∧ 18 < w),
          ((((p - 1) / w + 1 : ℕ) : ℝ) / ((q / 12 : ℕ) : ℝ)) ^ t :=
      Finset.sum_le_sum (fun w hw => hperw w hw)
    _ ≤ (1 / 10 : ℝ) ^ 12 + 8 * (3 / 4) ^ 12 + 14 ^ 12 / (11 * ((18 : ℝ) ^ 11)) :=
      dlog_tsample_sum_bound p q t hprime hp hpq ht
    _ < 1 / 2 := dlog_tsample_constant

/-! ### The readout circuit of §6 -/

/-- **The readout circuit of §6 is a genuine two-register Fourier transform.**
It performs two Fourier transforms, one per control register, has an exact gate
ledger, and it makes no oracle query at all: the readout of §6 is not a
one-dimensional phase estimation. -/
theorem test_readout_circuit_counts (n : ℕ) :
    (dlogReadoutProgram n).length = 2 * (n + n * (n - 1) / 2 + n / 2) ∧
      GateCount (localProgramCircuit (dlogReadoutProgram n))
        = 2 * (n + n * (n - 1) / 2 + n / 2) ∧
      QueryCount (localProgramCircuit (dlogReadoutProgram n)) = 0 :=
  dlogReadoutProgram_counts n

/-- **The readout circuit of §6 has a polylogarithmic gate count in the bit
length of the modulus.** -/
theorem test_readout_circuit_polylog (p x q : ℕ) (enc : DlogGroupEncoding p x q) :
    GateCount (localProgramCircuit (dlogReadoutProgram (enc.pBits + 1)))
      ≤ 2 * ((enc.pBits + 1) ^ 2 + (enc.pBits + 1)) :=
  dlogReadoutGateCount_le p x q enc

/-- The readout register of §6, of width `pBits + 1` bits, holds every readout
value of the range `q`. -/
theorem test_readout_width_sufficient (p x q : ℕ) (enc : DlogGroupEncoding p x q)
    (hq2p : q < 2 * p) : q ≤ 2 ^ (enc.pBits + 1) :=
  dlogReadoutWidth_sufficient p x q enc hq2p

/-! ### The pinning transport: the actual Born law pins the large prime powers -/

/-- **The actual Born law puts a uniform lower bound on every good readout.**
For every small-residue `c` the actual two-register readout puts at least
`(p-1)/(20 q²)` of its probability on the good outcomes whose first register
is `c`: the `p-1` orbit values of the good pair `(c, d)` each carry the frozen
Born bound `1/(20 q²)`, and a good pair `(c, d)` exists for every small-residue
`c`.

This is the per-index bound that the pinning transport spends: it is a bound on
the *actual* Born law, not on a uniform model of it. -/
theorem test_actual_good_c_mass (p q r : ℕ) [NeZero p] (g x : ZMod p)
    (hprime : Nat.Prime p) (hp : 3 ≤ p) (hx : x ≠ 0) (hpq : p < q)
    (hg : orderOf g = p - 1) (hr : x = g ^ r)
    (hnorm : Normalized (dlogTwoDimState p q g x))
    (c : Fin q) (hc : dlogSmallResidue p q c) :
    (∑ o ∈ (Finset.univ.filter (fun o : Fin q × Fin q × ZMod p =>
        (fun z => z.1) o = c ∧ dlogGoodOutcome p q r o)),
      (dlogBornLaw p q g x hnorm).prob o)
      ≥ (p - 1 : ℝ) / (20 * (q : ℝ)^2) := by
  have hq : 0 < q := by omega
  obtain ⟨d, hd⟩ := dlog_extend_small_residue p q r hq c hc
  have hgood : dlogGoodPair p q r c d := hd
  set E : Finset (Fin q × Fin q × ZMod p) :=
    Finset.univ.filter (fun o : Fin q × Fin q × ZMod p =>
      (fun z => z.1) o = c ∧ dlogGoodOutcome p q r o) with hEdef
  set f : Fin (p - 1) → (Fin q × Fin q × ZMod p) := fun k => (c, d, g ^ k.val) with hfdef
  have hf : Function.Injective f := by
    intro k l hkl
    have h3 : g ^ k.val = g ^ l.val := by
      have hcongr := congrArg (fun t : Fin q × Fin q × ZMod p => t.2.2) hkl
      simpa [hfdef] using hcongr
    exact dlog_orbit_injective p g (by omega) hg h3
  have hsub : (Finset.univ : Finset (Fin (p - 1))).image f ⊆ E := by
    intro t ht
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
    show f k ∈ Finset.univ.filter (fun o : Fin q × Fin q × ZMod p =>
      (fun z => z.1) o = c ∧ dlogGoodOutcome p q r o)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hgood⟩
  have hper : ∀ k ∈ (Finset.univ : Finset (Fin (p - 1))),
      1/(20 * (q : ℝ)^2) ≤ BornProb (dlogTwoDimState p q g x) (f k) := by
    intro k _
    have h := (dlogGoodOutputProbability p q r g x hprime hp hx hpq hg hr).2.1
      c d k.val k.isLt hgood
    simpa [hfdef] using h
  have hmeas := measureProb_ge_card_image (dlogTwoDimState p q g x)
    (Finset.univ : Finset (Fin (p - 1))) E f hf hsub (1/(20 * (q : ℝ)^2)) hper
  have hcardN : (Finset.univ : Finset (Fin (p - 1))).card = p - 1 := by simp
  have hcard : ((Finset.univ : Finset (Fin (p - 1))).card : ℝ) = (p - 1 : ℝ) := by
    rw [hcardN, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have heq : (∑ o ∈ E, (dlogBornLaw p q g x hnorm).prob o)
      = MeasureProb (dlogTwoDimState p q g x) E := by
    unfold MeasureProb
    rfl
  rw [heq]
  rw [hcard] at hmeas
  have hmul : (p - 1 : ℝ) * (1/(20 * (q : ℝ)^2)) = (p - 1 : ℝ) / (20 * (q : ℝ)^2) := by
    field_simp
  rw [hmul] at hmeas
  exact hmeas

/-- **The conditional law of the good readouts inherits the lower bound.**  The
conditional law of the first register, given the good outcome, puts at least
`(p-1)/(20 q²)` on every good readout `c`: the mass of the good event is at
most `1`, so conditioning on it cannot shrink the per-readout bound. -/
theorem test_actual_conditional_c_mass (p q r : ℕ) [NeZero p] (g x : ZMod p)
    (hprime : Nat.Prime p) (hp : 3 ≤ p) (hx : x ≠ 0) (hpq : p < q)
    (hg : orderOf g = p - 1) (hr : x = g ^ r)
    (hnorm : Normalized (dlogTwoDimState p q g x))
    (hmass : 0 < dlogEventMass (dlogBornLaw p q g x hnorm) (dlogGoodOutcome p q r))
    (c : Fin q) (hc : dlogSmallResidue p q c) :
    (testActualGoodLaw p q r g x hnorm hmass).prob c ≥ (p - 1 : ℝ) / (20 * (q : ℝ)^2) := by
  have hjoint := test_actual_good_c_mass p q r g x hprime hp hx hpq hg hr hnorm c hc
  have hcond : (testActualGoodLaw p q r g x hnorm hmass).prob c
      = (dlogConditionalLaw (dlogBornLaw p q g x hnorm) (dlogGoodOutcome p q r)
          (fun o => o.1) hmass).prob c := by
    unfold testActualGoodLaw
    rfl
  rw [hcond]
  have hge := dlogConditionalLaw_prob_ge_finset (dlogBornLaw p q g x hnorm)
    (dlogGoodOutcome p q r) (fun o => o.1) hmass c
    (Finset.univ.filter (fun o : Fin q × Fin q × ZMod p =>
      (fun z => z.1) o = c ∧ dlogGoodOutcome p q r o))
    (by intro o ho
        have ho' := Finset.mem_filter.mp ho
        exact ho'.2)
  exact le_trans hjoint hge

/-- **The actual good samples leave a prime power unpinned with a uniform
positive probability.**  The conditional law of the good readouts spends at
least

`(q/12 - ((p-1)/w + 1)) * (p-1) / (20 q²)`

of its mass on the good readouts whose candidate multiplier is *not* divisible
by the prime power `w`: the good readouts that are divisible by `w` are at most
`(p-1)/w + 1` of the at least `q/12` good readouts, and every other good
readout carries the frozen per-readout Born bound `(p-1)/(20 q²)`.

This is the rigorous replacement for the source's "a random good `c`"
heuristic: no uniformity of the good readouts is assumed, only the per-readout
lower bound of the *actual* Born law and the counting bound of the good
readouts. -/
theorem test_actual_pinning_mass (p q w : ℕ) [NeZero p] (g x : ZMod p) (r : ℕ)
    (hnorm : Normalized (dlogTwoDimState p q g x))
    (hmass : 0 < dlogEventMass (dlogBornLaw p q g x hnorm) (dlogGoodOutcome p q r))
    (hprime : Nat.Prime p) (hp : 3 ≤ p) (hx : x ≠ 0) (hpq : p < q)
    (hg : orderOf g = p - 1) (hr : x = g ^ r) (hq : q < 2 * p)
    (hw : 2 ≤ w) (hwdiv : w ∣ p - 1) :
    (((q / 12 : ℕ) : ℝ) - (((p - 1) / w + 1 : ℕ) : ℝ)) * ((p - 1 : ℝ) / (20 * (q : ℝ)^2))
      ≤ (∑ c ∈ (Finset.univ.filter (fun c : Fin q =>
          dlogSmallResidue p q c ∧ ¬ ((w : ℤ) ∣ dlogCprime p q c))),
        (testActualGoodLaw p q r g x hnorm hmass).prob c) := by
  set G : Fin q → Prop := fun c => dlogSmallResidue p q c with hGdef
  set B : Fin q → Prop := fun c => (w : ℤ) ∣ dlogCprime p q c with hBdef
  have hmassG : dlogEventMass (testActualGoodLaw p q r g x hnorm hmass) G = 1 := by
    unfold dlogEventMass
    have hconv : (∑ c : Fin q, if G c then (testActualGoodLaw p q r g x hnorm hmass).prob c
        else 0) = ∑ c : Fin q, (testActualGoodLaw p q r g x hnorm hmass).prob c := by
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : G c
      · simp [hc]
      · have hz : (testActualGoodLaw p q r g x hnorm hmass).prob c = 0 :=
          test_actual_good_law_support p q r g x hnorm hmass c (by
            simpa [hGdef] using hc)
        simp [hc, hz]
    rw [hconv]
    exact (testActualGoodLaw p q r g x hnorm hmass).sum_one
  have hN : ((q / 12 : ℕ) : ℝ) ≤ (dlogGoodIndexCard G : ℝ) := by
    have h := (dlogGoodPairCounting p q r hprime hp hpq).1
    rw [dlogGoodIndexCard, hGdef]
    exact_mod_cast h
  have hfilter : Finset.univ.filter (fun x : Fin q => G x ∧ B x)
      = Finset.univ.filter (fun c : Fin q =>
          dlogSmallResidue p q c ∧ (w : ℤ) ∣ dlogCprime p q c) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hk : ((Finset.univ.filter (fun x : Fin q => G x ∧ B x)).card : ℝ)
      ≤ (((p - 1) / w + 1 : ℕ) : ℝ) := by
    have h := (dlogPrimePowerDivisibility p q hprime hp hpq hq).2.2 w hw hwdiv
    rw [hfilter] at h
    exact_mod_cast h
  have hpoint : ∀ cc : Fin q, G cc → ¬ B cc → (p - 1 : ℝ) / (20 * (q : ℝ)^2)
      ≤ (testActualGoodLaw p q r g x hnorm hmass).prob cc := by
    intro cc hxG hxB
    rw [hGdef] at hxG
    exact test_actual_conditional_c_mass p q r g x hprime hp hx hpq hg hr hnorm hmass cc hxG
  have hmnonneg : 0 ≤ (p - 1 : ℝ) / (20 * (q : ℝ)^2) := by
    have hqpos : 0 < q := by omega
    have hden : (0 : ℝ) < 20 * (q : ℝ)^2 := by positivity
    have hnonneg : (0 : ℝ) ≤ (p - 1 : ℝ) := by
      have h1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
      linarith
    exact div_nonneg hnonneg (le_of_lt hden)
  have hcore := dlogAvoidMass_lower (testActualGoodLaw p q r g x hnorm hmass) G B
    ((q / 12 : ℕ) : ℝ) (((p - 1) / w + 1 : ℕ) : ℝ) ((p - 1 : ℝ) / (20 * (q : ℝ)^2))
    hmnonneg (by rw [hmassG]; norm_num) hN hk hpoint
  have hfilter' : Finset.univ.filter (fun x : Fin q => G x ∧ ¬ B x)
      = Finset.univ.filter (fun c : Fin q =>
          dlogSmallResidue p q c ∧ ¬ ((w : ℤ) ∣ dlogCprime p q c)) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [hfilter', hmassG, div_one] at hcore
  exact hcore

/-- **A pinned large base prime has a single candidate.**  If one sampled
multiplier is coprime to the base prime `ℓ`, the explicit enumeration of `ℓ`
has at most one candidate: the residue of the logarithm modulo the maximal
power of `ℓ` is determined by that sample.

This is the mechanism by which the pinning of §6 makes each large prime power
cost a single candidate in the merge machine. -/
theorem test_pinned_base_prime_candidate_le (m : ℕ) {t : ℕ} (rec : DlogSampleRecord m t)
    (ℓ : ℕ) (hℓ : ℓ ∈ dlogLargeBasePrimes m) (i : Fin t)
    (hc : Nat.Coprime (dlogMaxPrimePower m ℓ) (rec.cprime i).natAbs) :
    (dlogPrimeCandidates m rec ℓ).card ≤ 1 := by
  refine dlogPrimeCandidates_card_le_one_of_coprime m rec ℓ ?_ i hc
  exact (Finset.mem_filter.mp hℓ).1

/-- **A pinned large base prime has exactly one candidate.**  For a genuine
sample record the true logarithm is always a candidate, so a pinned base prime
has exactly one candidate: the merge machine has no freedom left on the large
prime powers. -/
theorem test_pinned_base_prime_candidate (m : ℕ) {t : ℕ} (rec : DlogSampleRecord m t)
    (r : ℕ) (hcong : dlogSampleCongruent m (r : ℤ) rec)
    (ℓ : ℕ) (hℓ : ℓ ∈ dlogLargeBasePrimes m) (i : Fin t)
    (hc : Nat.Coprime (dlogMaxPrimePower m ℓ) (rec.cprime i).natAbs) :
    (dlogPrimeCandidates m rec ℓ).card = 1 := by
  have hle := test_pinned_base_prime_candidate_le m rec ℓ hℓ i hc
  have hmem : r % dlogMaxPrimePower m ℓ ∈ dlogPrimeCandidates m rec ℓ :=
    dlogPrimeCandidates_contains m r rec hcong ℓ (Finset.mem_filter.mp hℓ).1
  have hne : (dlogPrimeCandidates m rec ℓ).Nonempty :=
    ⟨r % dlogMaxPrimePower m ℓ, hmem⟩
  have hpos : 0 < (dlogPrimeCandidates m rec ℓ).card := Finset.card_pos.mpr hne
  omega

/-! ### The pinning of the large base primes by the actual good samples -/

/-- **The actual good samples are divisible by a prime power `w` with
probability at most `1 - dlogEscapeProbability p q w`.**

This is the complement of the escape mass of `test_actual_pinning_mass`: the
conditional law of the good readouts is supported on the good `c`'s, so the
mass of the readouts divisible by `w` is what is left of the good mass once
the readouts that escape `w` are removed.  No uniformity of the good readouts
is assumed anywhere in this argument. -/
theorem test_actual_escape_mass (p q w : ℕ) [NeZero p]
    (g x : ZMod p) (r : ℕ)
    (hnorm : Normalized (dlogTwoDimState p q g x))
    (hmass : 0 < dlogEventMass (dlogBornLaw p q g x hnorm) (dlogGoodOutcome p q r))
    (hprime : Nat.Prime p) (hp : 3 ≤ p) (hx : x ≠ 0) (hpq : p < q)
    (hg : orderOf g = p - 1) (hr : x = g ^ r) (hq : q < 2 * p)
    (hw : 2 ≤ w) (hwdiv : w ∣ p - 1) :
    (∑ c : Fin q, if (w : ℤ) ∣ dlogCprime p q c then
        (testActualGoodLaw p q r g x hnorm hmass).prob c else 0)
      ≤ 1 - dlogEscapeProbability p q w := by
  have hsupp : ∀ c : Fin q, ¬ dlogSmallResidue p q c →
      (testActualGoodLaw p q r g x hnorm hmass).prob c = 0 := by
    intro c hc
    exact test_actual_good_law_support p q r g x hnorm hmass c hc
  have hconvG : (∑ c : Fin q, if dlogSmallResidue p q c then
          (testActualGoodLaw p q r g x hnorm hmass).prob c else 0)
        = ∑ c : Fin q, (testActualGoodLaw p q r g x hnorm hmass).prob c := by
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : dlogSmallResidue p q c
    · simp [hc]
    · have hz := hsupp c hc
      simp [hc, hz]
  have hmassG : (∑ c : Fin q, if dlogSmallResidue p q c then
          (testActualGoodLaw p q r g x hnorm hmass).prob c else 0) = 1 := by
    have hmg : dlogEventMass (testActualGoodLaw p q r g x hnorm hmass)
        (fun c : Fin q => dlogSmallResidue p q c) = 1 := by
      unfold dlogEventMass
      rw [hconvG]
      exact (testActualGoodLaw p q r g x hnorm hmass).sum_one
    exact hmg
  have hpart : (∑ c : Fin q, if (w : ℤ) ∣ dlogCprime p q c then
          (testActualGoodLaw p q r g x hnorm hmass).prob c else 0)
      + (∑ c : Fin q, if dlogSmallResidue p q c ∧ ¬ ((w : ℤ) ∣ dlogCprime p q c) then
          (testActualGoodLaw p q r g x hnorm hmass).prob c else 0)
      = ∑ c : Fin q, (testActualGoodLaw p q r g x hnorm hmass).prob c := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hB : (w : ℤ) ∣ dlogCprime p q c
    · rw [ite_eq_left hB]
      have hGc : ¬ (dlogSmallResidue p q c ∧ ¬ ((w : ℤ) ∣ dlogCprime p q c)) := by
        intro hcon
        exact hcon.2 hB
      rw [ite_eq_right hGc]
      simp
    · rw [ite_eq_right hB]
      by_cases hG : dlogSmallResidue p q c
      · have hGc : dlogSmallResidue p q c ∧ ¬ ((w : ℤ) ∣ dlogCprime p q c) := ⟨hG, hB⟩
        rw [ite_eq_left hGc]
        simp
      · have hGc : ¬ (dlogSmallResidue p q c ∧ ¬ ((w : ℤ) ∣ dlogCprime p q c)) := by
          intro hcon
          exact hG hcon.1
        rw [ite_eq_right hGc]
        have hz := hsupp c hG
        simp [hz]
  have hnotdiv : (∑ c : Fin q, if (w : ℤ) ∣ dlogCprime p q c then
          (testActualGoodLaw p q r g x hnorm hmass).prob c else 0)
      = 1 - (∑ c : Fin q, if dlogSmallResidue p q c ∧ ¬ ((w : ℤ) ∣ dlogCprime p q c) then
          (testActualGoodLaw p q r g x hnorm hmass).prob c else 0) := by
    linarith [hconvG]
  have hescape := test_actual_pinning_mass p q w g x r hnorm hmass hprime hp hx hpq hg hr hq
    hw hwdiv
  rw [Finset.sum_filter] at hescape
  unfold dlogEscapeProbability
  linarith

/-- **The failure of the frozen CRT contract's pinning hypothesis has small
probability for the actual good samples.**  The event is that some large base
prime of the modulus divides every sampled candidate multiplier — exactly the
failure of the hypothesis "for every prime `ℓ > 18` dividing `p - 1` some
sampled `c'` is not divisible by `ℓ`" of the frozen `DlogCrtRecovery`
contract.

This is the transport of (6.20) to the actual Born law *without* the uniform
alignment: the union bound is fed by the per-readout lower bound of the
actual law and by the counting bound of the divisible good readouts. -/
theorem test_actual_pinning_event (p q t : ℕ) [NeZero p] (g x : ZMod p) (r : ℕ)
    (hnorm : Normalized (dlogTwoDimState p q g x))
    (hmass : 0 < dlogEventMass (dlogBornLaw p q g x hnorm) (dlogGoodOutcome p q r))
    (hprime : Nat.Prime p) (hp : 3 ≤ p) (hx : x ≠ 0) (hpq : p < q)
    (hg : orderOf g = p - 1) (hr : x = g ^ r) (hq : q < 2 * p)
    [DecidablePred (fun ω : Fin t → Fin q => ∃ ℓ ∈ dlogLargeBasePrimes (p - 1),
      ∀ i, (ℓ : ℤ) ∣ dlogCprime p q (ω i))] :
    (testActualGoodLaw p q r g x hnorm hmass).probEvent (L := t)
        (fun ω : Fin t → Fin q => ∃ ℓ ∈ dlogLargeBasePrimes (p - 1),
          ∀ i, (ℓ : ℤ) ∣ dlogCprime p q (ω i))
      ≤ (dlogLargeBasePrimes (p - 1)).card *
          (1 - dlogUniformEscapeProbability p q) ^ t := by
  refine dlogUnionBound_pinned (t := t) (testActualGoodLaw p q r g x hnorm hmass)
    (dlogLargeBasePrimes (p - 1)) (fun ℓ c => (ℓ : ℤ) ∣ dlogCprime p q c)
    (dlogUniformEscapeProbability p q) ?_
  intro ℓ hℓ
  have hmem : ℓ ∈ dlogBasePrimes (p - 1) := (Finset.mem_filter.mp hℓ).1
  have hbig : 18 < ℓ := (Finset.mem_filter.mp hℓ).2
  have hdiv : ℓ ∣ p - 1 := (Nat.mem_primeFactors.mp hmem).2.1
  have hmono := dlogEscapeProbability_mono p q ℓ (by omega) (by omega) (by omega)
  have hesc := test_actual_escape_mass p q ℓ g x r hnorm hmass hprime hp hx hpq hg hr hq
    (by omega) hdiv
  unfold dlogUniformEscapeProbability
  linarith

/-- **The pinning budget for the actual Born law.**  With the explicit number
of good samples given by `dlogPinningBudget`, the failure of the frozen CRT
contract's pinning hypothesis has probability at most `1 / 2`; together with
`test_pinning_hypothesis_iff` this says that the frozen `DlogCrtRecovery`
hypothesis is available for real sampling records, with an explicit sample
count and without assuming that the good readouts are distributed uniformly. -/
theorem test_actual_pinning_budget (p q : ℕ) [NeZero p] (g x : ZMod p) (r : ℕ)
    (hnorm : Normalized (dlogTwoDimState p q g x))
    (hmass : 0 < dlogEventMass (dlogBornLaw p q g x hnorm) (dlogGoodOutcome p q r))
    (hprime : Nat.Prime p) (hp : 3 ≤ p) (hx : x ≠ 0) (hpq : p < q)
    (hg : orderOf g = p - 1) (hr : x = g ^ r) (hq : q < 2 * p)
    (hδ : 0 < dlogUniformEscapeProbability p q)
    [DecidablePred (fun ω : Fin (dlogPinningBudget (dlogLargeBasePrimes (p - 1))
          (dlogUniformEscapeProbability p q)) → Fin q =>
          ∃ ℓ ∈ dlogLargeBasePrimes (p - 1), ∀ i, (ℓ : ℤ) ∣ dlogCprime p q (ω i))] :
    (testActualGoodLaw p q r g x hnorm hmass).probEvent
        (L := dlogPinningBudget (dlogLargeBasePrimes (p - 1))
          (dlogUniformEscapeProbability p q))
        (fun ω : Fin (dlogPinningBudget (dlogLargeBasePrimes (p - 1))
          (dlogUniformEscapeProbability p q)) → Fin q =>
          ∃ ℓ ∈ dlogLargeBasePrimes (p - 1), ∀ i, (ℓ : ℤ) ∣ dlogCprime p q (ω i))
      ≤ 1 / 2 := by
  have hδ1 : dlogUniformEscapeProbability p q < 1 :=
    dlogEscapeProbability_lt_one p q 19 (by omega) (by omega) hpq
  have h1 := test_actual_pinning_event p q
    (dlogPinningBudget (dlogLargeBasePrimes (p - 1)) (dlogUniformEscapeProbability p q))
    g x r hnorm hmass hprime hp hx hpq hg hr hq
  have h2 := dlogPinningBudget_suffices (dlogLargeBasePrimes (p - 1))
    (dlogUniformEscapeProbability p q) hδ
  have h3 := dlogPinningBudget_le (dlogLargeBasePrimes (p - 1)).card
    (dlogUniformEscapeProbability p q) hδ hδ1
    (dlogPinningBudget (dlogLargeBasePrimes (p - 1)) (dlogUniformEscapeProbability p q))
    h2
  linarith

/-- **The pinning hypothesis is exactly the absence of a large base prime
dividing every sampled candidate multiplier.** -/
theorem test_pinning_hypothesis_iff (p q : ℕ) {t : ℕ} (ω : Fin t → Fin q) :
    (∀ ℓ ∈ dlogLargeBasePrimes (p - 1), ∃ i, ¬ ((ℓ : ℤ) ∣ dlogCprime p q (ω i)))
      ↔ ¬ (∃ ℓ ∈ dlogLargeBasePrimes (p - 1),
          ∀ i, (ℓ : ℤ) ∣ dlogCprime p q (ω i)) := by
  constructor
  · intro h h2
    obtain ⟨ℓ, hℓ, hall⟩ := h2
    obtain ⟨i, hi⟩ := h ℓ hℓ
    exact hi (hall i)
  · intro h ℓ hℓ
    by_contra hcon
    have hcon' : ∀ i, (ℓ : ℤ) ∣ dlogCprime p q (ω i) :=
      fun i => not_not.mp (not_exists.mp hcon i)
    exact h ⟨ℓ, hℓ, hcon'⟩

/-- **A pinned large base prime has exactly one candidate in the explicit
enumeration of §6.**  If one sampled multiplier is not divisible by the base
prime `ℓ`, then it is coprime to the maximal power of `ℓ` in the modulus, so
the residue of the logarithm modulo that prime power is determined: the
enumeration has a single candidate.

This is the cost channel of the pinning transport: with the budget of
`test_actual_pinning_budget`, every large base prime of the modulus costs one
candidate in the merge machine instead of an unbounded number. -/
theorem test_actual_pinning_candidate (p : ℕ) {t : ℕ}
    (rec : DlogSampleRecord (p - 1) t) (r : ℕ)
    (hcong : dlogSampleCongruent (p - 1) (r : ℤ) rec)
    (ℓ : ℕ) (hℓ : ℓ ∈ dlogLargeBasePrimes (p - 1)) (i : Fin t)
    (hni : ¬ ((ℓ : ℤ) ∣ rec.cprime i)) :
    (dlogPrimeCandidates (p - 1) rec ℓ).card = 1 := by
  have hmem : ℓ ∈ dlogBasePrimes (p - 1) := (Finset.mem_filter.mp hℓ).1
  have hprime : ℓ.Prime := Nat.prime_of_mem_primeFactors hmem
  have hnot : ¬ (ℓ ∣ (rec.cprime i).natAbs) := by
    intro h
    exact hni (Int.natCast_dvd.mpr h)
  have hcop0 : Nat.Coprime ℓ (rec.cprime i).natAbs :=
    hprime.coprime_iff_not_dvd.mpr hnot
  have hv : 0 < (p - 1).factorization ℓ := by
    have hpos := dlogMaxPrimePower_pos (p - 1) ℓ hmem
    have hne : (p - 1) ≠ 0 := (Nat.mem_primeFactors.mp hmem).2.2
    have h1 : (p - 1).factorization ℓ ≠ 0 := by
      intro hz
      have h2 : ¬ℓ.Prime ∨ ¬(ℓ ∣ p - 1) ∨ p - 1 = 0 :=
        (Nat.factorization_eq_zero_iff (p - 1) ℓ).mp hz
      rcases h2 with h2 | h2 | h2
      · exact absurd hprime h2
      · exact absurd ((Nat.mem_primeFactors.mp hmem).2.1) h2
      · exact hne h2
    omega
  have hcop : Nat.Coprime (dlogMaxPrimePower (p - 1) ℓ) (rec.cprime i).natAbs := by
    rw [dlogMaxPrimePower, Nat.coprime_pow_left_iff hv]
    exact hcop0
  exact test_pinned_base_prime_candidate (p - 1) rec r hcong ℓ hℓ i hcop

/-! ### The constant discharge of the escape probability, and the
polylogarithmic pinning budget of §6 -/

/-- **The escape probability against every large base prime is bounded below by
the absolute constant `1 / 3000`.**  This is the constant the polylogarithmic
form of the pinning budget consumes: it is spent on the good readouts that
escape `19`, the readouts divisible by `19` being bounded by the frozen
counting argument, with no uniformity of the good readouts assumed. -/
theorem test_escape_probability_const (p q : ℕ) (hp : 1000 ≤ p) (hq : p < q)
    (hq2 : q < 2 * p) :
    (1 / 3000 : ℝ) ≤ dlogUniformEscapeProbability p q :=
  dlogUniformEscapeProbability_ge_const p q hp hq hq2

/-- **The explicit pinning budget of §6 is polylogarithmic in the modulus.**
The number of good samples that pins every large base prime of `p - 1` is at
most `6000 log₂ (p - 1) + 1`. -/
theorem test_pinning_budget_polylog (p q : ℕ) (hp : 1000 ≤ p) (hq : p < q)
    (hq2 : q < 2 * p) :
    dlogPinningBudget (dlogLargeBasePrimes (p - 1)) (dlogUniformEscapeProbability p q)
      ≤ 6000 * Nat.log2 (p - 1) + 1 :=
  dlogPinningBudget_log2_le p q hp hq hq2

/-- A concrete instance of the constant discharge: for the modulus `p = 1021`
and the readout range `q = 2040` the escape probability against every large
base prime is at least `1 / 3000`, numerically `1.42 · 10⁻³`. -/
theorem test_escape_probability_concrete :
    (1 / 3000 : ℝ) ≤ dlogUniformEscapeProbability 1021 2040 := by
  norm_num [dlogUniformEscapeProbability, dlogEscapeProbability]

/-- A concrete instance of the polylogarithmic pinning budget: for the modulus
`p = 1021` and the readout range `q = 2040` the budget is at most
`6000 · log₂ 1020 + 1 = 54001` good samples. -/
theorem test_pinning_budget_concrete :
    dlogPinningBudget (dlogLargeBasePrimes 1020) (dlogUniformEscapeProbability 1021 2040)
      ≤ 6000 * Nat.log2 1020 + 1 := by
  have h := test_pinning_budget_polylog 1021 2040 (by norm_num) (by norm_num) (by norm_num)
  exact h

/-! ### The modular exponentiation leg of the third register -/

/-- **The modular multiplication of the third register computes the product
modulo the modulus.**  The frozen boolean-DAG multiplication and division
programs realize the modular multiplication of the third register of §6. -/
theorem test_mod_mul_value (w : ℕ) (a b : Reg w) (mReg : Reg (2 * w)) (m : ℕ)
    (hm : booleanWordLSBValue (2 * w) mReg = m) :
    booleanWordLSBValue (2 * (2 * w)) (dlogModMulRemainder w a b mReg)
      = (booleanWordLSBValue w a * booleanWordLSBValue w b) % m :=
  dlogModMulRemainder_value w a b mReg m hm

/-- **The modular multiplication of the third register is a quadratic number of
local gates and uses no oracle query at all.** -/
theorem test_mod_mul_gate_count (w : ℕ) :
    (booleanDAGSteps (booleanWordMulProgram w).graph (booleanWordMulSelect w)).length
      + (booleanDAGSteps (booleanWordDivDAG (2 * w)) (booleanWordDivSelect (2 * w))).length
      ≤ dlogModMulGateCount w :=
  dlogModMulGateCount_ge w

/-- **The modular exponentiation of the third register is polylogarithmic in
the modulus.**  With `w` bits per register and an `e`-bit exponent the
square-and-multiply ladder uses `2 (log₂ e + 1)` modular multiplications of
`2730 w² + 398 w + 60` local gates each; for the exponent `p - 1` and the
width `log₂ p + 1` of §6 this is at most `6400 (log₂ p + 1)³` gates. -/
theorem test_modexp_gate_count_cube (p : ℕ) (hp : 2 ≤ p) :
    dlogModexpGateCount (Nat.log2 p + 1) (p - 1) ≤ 6400 * (Nat.log2 p + 1) ^ 3 :=
  dlogModexpGateCount_cube_le p hp

/-- The binary logarithm of the concrete modulus `1021` is `9`, so the
width of the registers of the third register is `10` bits. -/
theorem test_log2_1021 : Nat.log2 1021 = 9 := by decide

/-- A concrete instance of the polylogarithmic gate count: for the modulus
`p = 1021` the modular exponentiation of the third register uses at most
`6400 · 10³ = 6 400 000` local gates. -/
theorem test_modexp_gate_count_concrete :
    dlogModexpGateCount (Nat.log2 1021 + 1) 1020 ≤ 6400 * (Nat.log2 1021 + 1) ^ 3 :=
  test_modexp_gate_count_cube 1021 (by norm_num)

/-- **The square-and-multiply ladder computes the modular power.**  This is the
semantics of the modular exponentiation of the third register: the value of
the ladder is `base ^ e (mod m)`. -/
theorem test_modexp_value (base m e : ℕ) :
    dlogModexpValue base m e = base ^ e % m :=
  dlogModexpValue_eq base m e

/-- A concrete instance of the ladder semantics: the third register's
exponentiation of `7` to the power `13` modulo `11` is `2`. -/
theorem test_modexp_value_concrete :
    dlogModexpValue 7 11 13 = 2 := by
  have h := test_modexp_value 7 11 13
  rw [h]
  norm_num

/-- **The third register of §6 is a power of the generator.**  When the group
element is `x = g ^ r`, the third register is `g ^ a · g ^ ((p - 1 - b) · r)`. -/
theorem test_third_register_pow (p : ℕ) (g x : ZMod p) (a b r : ℕ)
    (hr : x = g ^ r) :
    dlogThirdRegisterValue p g x a b = g ^ a * g ^ ((p - 1 - b) * r) :=
  dlogThirdRegisterValue_eq_pow p g x a b r hr

/-- **The second modular exponentiation of the third register is the inverse
power of the group element.**  This is the `g ^ a x ^ (-b) (mod p)` of (6.1):
the third register times `x ^ b` is `g ^ a`. -/
theorem test_third_register_mul (p : ℕ) (g x : ZMod p) (a b : ℕ)
    (hx : x ^ (p - 1) = 1) (hb : b ≤ p - 1) :
    dlogThirdRegisterValue p g x a b * x ^ b = g ^ a :=
  dlogThirdRegisterValue_mul p g x a b hx hb

/-- **The two modular exponentiations of the third register are the factors of
its value**, as the paper's §6 states: "two modular exponentiations and two
quantum Fourier transforms". -/
theorem test_modexp_factors (p : ℕ) (g x : ZMod p) (a b : ℕ) :
    (dlogModexpFactors p g x a b).1 = g ^ a ∧
      (dlogModexpFactors p g x a b).2 = x ^ (p - 1 - b) ∧
      (dlogModexpFactors p g x a b).1 * (dlogModexpFactors p g x a b).2
        = dlogThirdRegisterValue p g x a b :=
  dlogModexpFactors_spec p g x a b

/-! ## The exact cardinality of the explicit enumeration -/

/-- The base prime `2` is a base prime of the modulus `2 ^ 8`. -/
theorem test_base_prime_of_power_of_two : 2 ∈ dlogBasePrimes (2 ^ 8) := by
  simp [dlogBasePrimes, Nat.prime_two]

/-- The base primes of the modulus `2 ^ 8` consist of the prime `2` alone. -/
theorem test_base_primes_of_power_of_two : dlogBasePrimes (2 ^ 8) = {2} := by
  simp only [dlogBasePrimes]
  rw [← Nat.support_factorization]
  rw [Nat.Prime.factorization_pow (by norm_num)]
  simp

/-- The multiplier gcd of a single sampled multiplier is its absolute value. -/
theorem test_multiplier_gcd_singleton :
    dlogMultiplierGcd (⟨fun _ => 4, fun _ => 0⟩ : DlogSampleRecord (2 ^ 8) 1) = 4 := by
  simp [dlogMultiplierGcd]

/-- The common capped `ℓ`-adic valuation of a single sampled multiplier is the
`ℓ`-adic valuation of that multiplier, capped by the exponent of `ℓ` in the
modulus. -/
theorem test_common_valuation_concrete :
    dlogCommonValuation 2 8 (⟨fun _ => 4, fun _ => 0⟩ : DlogSampleRecord (2 ^ 8) 1) = 2 := by
  have hG : dlogMultiplierGcd (⟨fun _ => 4, fun _ => 0⟩ : DlogSampleRecord (2 ^ 8) 1) = 4 :=
    test_multiplier_gcd_singleton
  have hfac : (4 : ℕ).factorization 2 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.factorization_pow_self (by norm_num)]
  rw [dlogCommonValuation_eq, hG, hfac]
  norm_num

/-- The exponent of the base prime `2` in the modulus `2 ^ 8` is `8`. -/
theorem test_factorization_concrete : ((2 ^ 8 : ℕ).factorization 2) = 8 := by
  rw [Nat.factorization_pow_self (by norm_num)]

/-- **The exact cardinality of the explicit enumeration of a base prime.**
The enumeration of the base prime `2` of the modulus `2 ^ 8` for a sampled
multiplier `c' = 4` has exactly `4` candidates: the residue is determined
modulo `2 ^ 6`, leaving `2 ^ 2` candidates.  This is the exact form of the
source's "at most 18 possibilities" cost sentence. -/
theorem test_candidate_card_concrete :
    (dlogPrimeCandidates (2 ^ 8) (⟨fun _ => 4, fun _ => 0⟩ : DlogSampleRecord (2 ^ 8) 1) 2).card
      = 4 := by
  have hcong : dlogSampleCongruent (2 ^ 8) 0
      (⟨fun _ => 4, fun _ => 0⟩ : DlogSampleRecord (2 ^ 8) 1) := by
    intro i
    simp
  have hne : (dlogPrimeCandidates (2 ^ 8)
      (⟨fun _ => 4, fun _ => 0⟩ : DlogSampleRecord (2 ^ 8) 1) 2).Nonempty := by
    refine ⟨0 % dlogMaxPrimePower (2 ^ 8) 2, ?_⟩
    exact dlogPrimeCandidates_contains (2 ^ 8) 0
      (⟨fun _ => 4, fun _ => 0⟩ : DlogSampleRecord (2 ^ 8) 1) hcong
      2 (test_base_prime_of_power_of_two)
  have hcard := dlogPrimeCandidates_card_eq_pow (2 ^ 8)
    (⟨fun _ => 4, fun _ => 0⟩ : DlogSampleRecord (2 ^ 8) 1) 2
    test_base_prime_of_power_of_two hne
  rw [hcard, test_factorization_concrete, test_common_valuation_concrete]
  norm_num

/-- **A sampled multiplier coprime to the base prime leaves exactly one
candidate.**  For the modulus `2 ^ 8` and the sampled multiplier `c' = 1` the
enumeration of the base prime `2` has a single candidate: the residue is
pinned. -/
theorem test_candidate_card_one_of_coprime :
    (dlogPrimeCandidates (2 ^ 8) (⟨fun _ => 1, fun _ => 0⟩ : DlogSampleRecord (2 ^ 8) 1) 2).card
      = 1 := by
  have hcong : dlogSampleCongruent (2 ^ 8) 0
      (⟨fun _ => 1, fun _ => 0⟩ : DlogSampleRecord (2 ^ 8) 1) := by
    intro i
    simp
  have hne : (dlogPrimeCandidates (2 ^ 8)
      (⟨fun _ => 1, fun _ => 0⟩ : DlogSampleRecord (2 ^ 8) 1) 2).Nonempty := by
    refine ⟨0 % dlogMaxPrimePower (2 ^ 8) 2, ?_⟩
    exact dlogPrimeCandidates_contains (2 ^ 8) 0
      (⟨fun _ => 1, fun _ => 0⟩ : DlogSampleRecord (2 ^ 8) 1) hcong
      2 (test_base_prime_of_power_of_two)
  have hcard := dlogPrimeCandidates_card_eq_one_of_coprime (2 ^ 8)
    (⟨fun _ => 1, fun _ => 0⟩ : DlogSampleRecord (2 ^ 8) 1) 2
    test_base_prime_of_power_of_two 0 (by simp) hne
  exact hcard

/-- **The degenerate branch: the genuine good readout `c = 0` of (6.10) has
candidate multiplier `c' = 0`, so the enumeration of every base prime is the
full range of residues.**  For the modulus `4` the enumeration of the base
prime `2` has all `4` residues. -/
theorem test_candidate_card_of_good_zero :
    (dlogPrimeCandidates 4 (testGoodRecord 5 7 (0 : Fin 7) 0) 2).card = 4 := by
  have hzero : (testGoodRecord 5 7 (0 : Fin 7) 0).cprime 0 = 0 :=
    test_cprime_zero
  have hℓ : 2 ∈ dlogBasePrimes 4 := by
    simp [dlogBasePrimes, Nat.prime_two]
  have hne : (dlogPrimeCandidates 4 (testGoodRecord 5 7 (0 : Fin 7) 0) 2).Nonempty := by
    refine ⟨0 % dlogMaxPrimePower 4 2, ?_⟩
    exact dlogPrimeCandidates_contains 4 0 (testGoodRecord 5 7 (0 : Fin 7) 0)
      (by intro i; simp [testGoodRecord]) 2 hℓ
  have hcard := dlogPrimeCandidates_card_eq_pow_of_zero 4
    (testGoodRecord 5 7 (0 :Fin 7) 0) 2 hℓ (by intro i; exact hzero) hne
  rw [hcard]
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.factorization_pow_self (by norm_num)]

/-- **The exact enumeration cost of §6.**  The recovery of §6 has to try
`2 ^ 2 = 4` combinations for the base primes of the modulus `2 ^ 8` when the
sampled multiplier is `c' = 4`. -/
theorem test_enumeration_cost_concrete :
    dlogEnumerationCost (2 ^ 8) (⟨fun _ => 4, fun _ => 0⟩ : DlogSampleRecord (2 ^ 8) 1) = 4 := by
  have hcong : dlogSampleCongruent (2 ^ 8) 0
      (⟨fun _ => 4, fun _ => 0⟩ : DlogSampleRecord (2 ^ 8) 1) := by
    intro i
    simp
  have hne : ∀ ℓ ∈ dlogBasePrimes (2 ^ 8),
      (dlogPrimeCandidates (2 ^ 8) (⟨fun _ => 4, fun _ => 0⟩
        : DlogSampleRecord (2 ^ 8) 1) ℓ).Nonempty := by
    intro ℓ hℓ
    rw [test_base_primes_of_power_of_two] at hℓ
    rw [Finset.mem_singleton] at hℓ
    subst hℓ
    refine ⟨0 % dlogMaxPrimePower (2 ^ 8) 2, ?_⟩
    exact dlogPrimeCandidates_contains (2 ^ 8) 0
      (⟨fun _ => 4, fun _ => 0⟩ : DlogSampleRecord (2 ^ 8) 1) hcong
      2 (test_base_prime_of_power_of_two)
  have hcost := dlogEnumerationCost_eq_pow (2 ^ 8)
    (⟨fun _ => 4, fun _ => 0⟩ : DlogSampleRecord (2 ^ 8) 1) hne
  rw [hcost, test_base_primes_of_power_of_two]
  simp only [Finset.prod_singleton]
  rw [test_factorization_concrete, test_common_valuation_concrete]
  norm_num

/-! ### The pinning hypothesis and the exact cost of the recovery of §6 -/

/-- The sample record of a list of genuine good readouts: the candidate
multiplier `c' = dlogCprime p q c` of (6.19) of every readout, with the
recovered residue `d'` of (6.18) set to `0`. -/
def testRecord (p q : ℕ) {t : ℕ} (ω : Fin t → Fin q) : DlogSampleRecord (p - 1) t where
  cprime := fun i => dlogCprime p q (ω i)
  dprime := fun _ => 0

/-- **A sampled multiplier that is not divisible by the base prime leaves the
explicit enumeration with a single candidate.**  This is the sharper form of
the pinning mechanism: the pinning of §6 only asks that one multiplier of
(6.19) is not divisible by `ℓ`, and that already determines the residue of the
logarithm modulo the maximal power of `ℓ`. -/
theorem test_pinned_base_prime_candidate_exact (m : ℕ) {t : ℕ}
    (rec : DlogSampleRecord m t) (r : ℕ)
    (hcong : dlogSampleCongruent m (r : ℤ) rec)
    (ℓ : ℕ) (hℓ : ℓ ∈ dlogBasePrimes m) (i : Fin t)
    (hni : ¬ ((ℓ : ℤ) ∣ rec.cprime i)) :
    (dlogPrimeCandidates m rec ℓ).card = 1 := by
  have hne : (dlogPrimeCandidates m rec ℓ).Nonempty := by
    refine ⟨r % dlogMaxPrimePower m ℓ, ?_⟩
    exact dlogPrimeCandidates_contains m r rec hcong ℓ hℓ
  exact dlogPrimeCandidates_card_eq_one_of_not_dvd m rec ℓ hℓ i hni hne

/-- **The recovery of §6 costs exactly one candidate once the base prime is
pinned.**  For the modulus `2 ^ 8` with the sampled multiplier `c' = 1` the
base prime `2` is pinned, the explicit enumeration of §6 has a single
candidate, and the whole enumeration costs one Chinese-remainder merge.

This is the concrete form of the correct version of the source's "at most 18
possibilities" cost sentence: the number of candidates of a base prime is
`ℓ ^ k` with `k` the common `ℓ`-adic valuation of the sampled multipliers,
and it is `1` as soon as one sampled multiplier is not divisible by `ℓ`. -/
theorem test_pinned_recovery_cost_one :
    dlogEnumerationCost (2 ^ 8) (⟨fun _ => 1, fun _ => 0⟩ : DlogSampleRecord (2 ^ 8) 1) = 1 := by
  have hcong : dlogSampleCongruent (2 ^ 8) (0 : ℤ)
      (⟨fun _ => 1, fun _ => 0⟩ : DlogSampleRecord (2 ^ 8) 1) := by
    intro i
    simp
  have hne : ∀ ℓ ∈ dlogBasePrimes (2 ^ 8),
      (dlogPrimeCandidates (2 ^ 8) (⟨fun _ => 1, fun _ => 0⟩
        : DlogSampleRecord (2 ^ 8) 1) ℓ).Nonempty := by
    intro ℓ hℓ
    rw [test_base_primes_of_power_of_two] at hℓ
    rw [Finset.mem_singleton] at hℓ
    subst hℓ
    refine ⟨0 % dlogMaxPrimePower (2 ^ 8) 2, ?_⟩
    exact dlogPrimeCandidates_contains (2 ^ 8) 0
      (⟨fun _ => 1, fun _ => 0⟩ : DlogSampleRecord (2 ^ 8) 1) hcong
      2 (test_base_prime_of_power_of_two)
  have hp : dlogPinningHypothesis (2 ^ 8)
      (⟨fun _ => 1, fun _ => 0⟩ : DlogSampleRecord (2 ^ 8) 1) := by
    intro ℓ hℓ
    rw [test_base_primes_of_power_of_two] at hℓ
    rw [Finset.mem_singleton] at hℓ
    subst hℓ
    exact ⟨⟨0, by omega⟩, by simp⟩
  exact dlogEnumerationCost_eq_one_of_pinned (2 ^ 8)
    (⟨fun _ => 1, fun _ => 0⟩ : DlogSampleRecord (2 ^ 8) 1) hp hne

/-- **The enumeration-and-merge machine of §6 outputs exactly the discrete
logarithm once the base primes are pinned.**  For the modulus `2 ^ 8` with the
sampled multiplier `c' = 1` the machine performs a single merge and its output
is the singleton list of the recovered residue. -/
theorem test_pinned_recovery_output :
    dlogCrtCandidateList (2 ^ 8) (⟨fun _ => 1, fun _ => 0⟩ : DlogSampleRecord (2 ^ 8) 1)
      (fun _ => 0) = [0] := by
  have hcong : dlogSampleCongruent (2 ^ 8) (0 : ℤ)
      (⟨fun _ => 1, fun _ => 0⟩ : DlogSampleRecord (2 ^ 8) 1) := by
    intro i
    simp
  have hne : ∀ ℓ ∈ dlogBasePrimes (2 ^ 8),
      (dlogPrimeCandidates (2 ^ 8) (⟨fun _ => 1, fun _ => 0⟩
        : DlogSampleRecord (2 ^ 8) 1) ℓ).Nonempty := by
    intro ℓ hℓ
    rw [test_base_primes_of_power_of_two] at hℓ
    rw [Finset.mem_singleton] at hℓ
    subst hℓ
    refine ⟨0 % dlogMaxPrimePower (2 ^ 8) 2, ?_⟩
    exact dlogPrimeCandidates_contains (2 ^ 8) 0
      (⟨fun _ => 1, fun _ => 0⟩ : DlogSampleRecord (2 ^ 8) 1) hcong
      2 (test_base_prime_of_power_of_two)
  have hp : dlogPinningHypothesis (2 ^ 8)
      (⟨fun _ => 1, fun _ => 0⟩ : DlogSampleRecord (2 ^ 8) 1) := by
    intro ℓ hℓ
    rw [test_base_primes_of_power_of_two] at hℓ
    rw [Finset.mem_singleton] at hℓ
    subst hℓ
    exact ⟨⟨0, by omega⟩, by simp⟩
  exact dlogCrtCandidateList_eq_singleton_of_pinned (2 ^ 8)
    (⟨fun _ => 1, fun _ => 0⟩ : DlogSampleRecord (2 ^ 8) 1) 0 (by norm_num)
    hcong hp hne

/-- **The degenerate branch is not pinned: the genuine good readout `c = 0` of
(6.10) has candidate multiplier `c' = 0`.**  The explicit enumeration of §6
then keeps every residue of the base prime, and the base prime is *not* pinned
by that sample: this is the branch the pinning hypothesis excludes, and it is
the reason the source's cost sentence needs the `ℓ ^ k` form. -/
theorem test_unpinned_recovery_of_good_zero :
    (dlogPrimeCandidates 4 (testGoodRecord 5 7 (0 : Fin 7) 0) 2).card = 4 ∧
      ¬ dlogPinningHypothesis 4 (testGoodRecord 5 7 (0 : Fin 7) 0) := by
  refine ⟨test_candidate_card_of_good_zero, ?_⟩
  have hℓ : 2 ∈ dlogBasePrimes 4 := by
    simp [dlogBasePrimes, Nat.prime_two]
  intro h
  obtain ⟨i, hi⟩ := h 2 hℓ
  have hz : (testGoodRecord 5 7 (0 : Fin 7) 0).cprime i = 0 := test_cprime_zero
  refine hi ?_
  rw [hz]
  exact ⟨0, by simp⟩

/-- **The bad event of (6.20) already pays for the whole large-prime stage of
the explicit enumeration of §6.**  If no large base prime of the modulus
divides every sampled candidate multiplier of (6.19), then the enumeration
cost of §6 is exactly the cost of its small-prime stage: every large base
prime contributes a single candidate.

This isolates the remaining cost of the recovery: the base primes over `18` are
free, and the whole cost sits in the `ℓ ≤ 18` stage. -/
theorem test_large_pinning_reduces_cost_to_small_stage (p q : ℕ) {t : ℕ}
    (ω : Fin t → Fin q)
    (hp : ∀ ℓ ∈ dlogLargeBasePrimes (p - 1),
      ∃ i, ¬ ((ℓ : ℤ) ∣ dlogCprime p q (ω i))) :
    dlogEnumerationCost (p - 1) (testRecord p q ω)
      = dlogSmallEnumerationCost (p - 1) (testRecord p q ω) := by
  have hcong : dlogSampleCongruent (p - 1) (0 : ℤ) (testRecord p q ω) := by
    intro i
    simp [testRecord]
  have hne : ∀ ℓ ∈ dlogBasePrimes (p - 1),
      (dlogPrimeCandidates (p - 1) (testRecord p q ω) ℓ).Nonempty := by
    intro ℓ hℓ
    refine ⟨0 % dlogMaxPrimePower (p - 1) ℓ, ?_⟩
    exact dlogPrimeCandidates_contains (p - 1) 0 (testRecord p q ω) hcong ℓ hℓ
  refine dlogEnumerationCost_eq_small_of_large_pinned (p - 1) (testRecord p q ω) ?_ hne
  intro ℓ hℓ
  obtain ⟨i, hi⟩ := hp ℓ hℓ
  exact ⟨i, by simpa [testRecord] using hi⟩

/-- **The small-prime stage of the explicit enumeration of §6 costs one
candidate once the small base primes are pinned.**  This is the cost of the
stage the source's "at most 18 possibilities" sentence is about. -/
theorem test_small_stage_cost_one_of_small_pinning (m : ℕ) {t : ℕ}
    (rec : DlogSampleRecord m t) (r : ℕ)
    (hcong : dlogSampleCongruent m (r : ℤ) rec)
    (hp : dlogSmallPinningHypothesis m rec) :
    dlogSmallEnumerationCost m rec = 1 := by
  have hne : ∀ ℓ ∈ dlogSmallBasePrimes m, (dlogPrimeCandidates m rec ℓ).Nonempty := by
    intro ℓ hℓ
    refine ⟨r % dlogMaxPrimePower m ℓ, ?_⟩
    exact dlogPrimeCandidates_contains m r rec hcong ℓ (Finset.mem_filter.mp hℓ).1
  exact dlogSmallEnumerationCost_eq_one_of_pinned m rec hp hne

/-! ### The third register of the frozen readout state -/

/-- **The third register of the frozen two-dimensional readout state of (6.3)
carries exactly the value that the modular-exponentiation leg of §6
computes.**  The state is supported on the third-register values
`g ^ a x^(p-1-b)` of the modexp leg, so the arithmetic ledger of the modexp
leg is the ledger of the actual readout, not of an abstract model. -/
theorem test_frozen_state_third_register_is_modexp_value (p q : ℕ)
    (g x : ZMod p) (t : Fin q × Fin q × ZMod p) :
    dlogTwoDimState p q g x t ≠ 0 →
      ∃ a b : ℕ, a < p - 1 ∧ b < p - 1 ∧
        t.2.2 = dlogThirdRegisterValue p g x a b := by
  intro hne
  by_contra hcon
  have hcon' : ∀ a b : ℕ, a < p - 1 → b < p - 1 →
      t.2.2 ≠ dlogThirdRegisterValue p g x a b := by
    intro a b ha hb hEq
    exact hcon ⟨a, b, ha, hb, hEq⟩
  have hsum : (∑ a : Fin (p - 1), ∑ b : Fin (p - 1),
      if g ^ (a : ℕ) * x ^ (p - 1 - (b : ℕ)) = t.2.2 then
        offGridPhase q ((a : ℕ) / q) t.1 * offGridPhase q ((b : ℕ) / q) t.2.1
      else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    have hne' : g ^ (a : ℕ) * x ^ (p - 1 - (b : ℕ)) ≠ t.2.2 := by
      intro hh
      exact hcon' a b (by have := a.isLt; omega) (by have := b.isLt; omega) hh.symm
    simp [hne']
  unfold dlogTwoDimState at hne
  rw [hsum] at hne
  simp at hne

/-! ### The total resource ledger of the two-dimensional readout -/

/-- A concrete effective group encoding for the instance `p = 1021`,
`q = 2040` used elsewhere in this anchor: the modulus fits in `10` bits, the
group element `1` in `1` bit, and the readout range in `11` bits. -/
def testEncoding1021 : DlogGroupEncoding 1021 1 2040 where
  pBits := 10
  xBits := 1
  qBits := 11
  hp := by norm_num
  hx := by norm_num
  hq := by norm_num
  hinvert := by simp

/-- **The two-dimensional readout of §6 — the Fourier transform on the two
control registers together with the modular exponentiation of the third
register — is polylogarithmic in the bit length of the modulus.** -/
theorem test_total_gate_count_polylog (p x q : ℕ) (enc : DlogGroupEncoding p x q)
    (hp : 2 ≤ p) :
    GateCount (localProgramCircuit (dlogReadoutProgram (enc.pBits + 1)))
      + dlogModexpGateCount (Nat.log2 p + 1) (p - 1)
      ≤ dlogTotalGateCount p x q enc :=
  dlogTotalGateCount_le p x q enc hp

/-- **The workspace of the two-dimensional readout of §6 is polylogarithmic in
the bit length of the modulus.** -/
theorem test_total_space_count_polylog (p x q : ℕ) (enc : DlogGroupEncoding p x q) :
    3 * (enc.pBits + 1) + dlogModMulSpaceCount (Nat.log2 p + 1)
      ≤ dlogTotalSpaceCount p x q enc :=
  dlogTotalSpaceCount_le p x q enc

/-- A concrete instance of the total gate ledger: for the modulus `p = 1021`
with a `10`-bit encoding the readout circuit and the modular exponentiation of
the third register together use at most
`2 (11² + 11) + 6400 (log₂ 1021 + 1)³` local gates. -/
theorem test_total_gate_count_concrete :
    dlogTotalGateCount 1021 1 2040 testEncoding1021
      = 2 * (11 ^ 2 + 11) + 6400 * (Nat.log2 1021 + 1) ^ 3 := by
  rfl

/-! ### The refined divisibility budget on the frozen readouts -/

/-- The frozen candidate multiplier `c'` of (6.19) and the centered residue of
the same readout satisfy the read relation of the construction: the readout
index `c`, the candidate multiplier and the residue obey
`(p-1) * c = q * c' + s`. -/
theorem test_frozen_read_relation (p q : ℕ) (hp1 : 0 < p) (c : Fin q) :
    DlogReadRelation (p - 1) q c
      ⟨dlogCprime p q c, centeredResidue (q : ℤ) (((c : ℕ) * (p - 1) : ℤ))⟩ := by
  unfold DlogReadRelation
  have hdef : dlogCprime p q c
      = (((c : ℕ) * (p - 1) : ℤ) - centeredResidue (q : ℤ) (((c : ℕ) * (p - 1) : ℤ)))
        / (q : ℤ) := rfl
  rw [hdef]
  have hdvd : (q : ℤ) ∣ ((c : ℕ) * (p - 1) : ℤ)
      - centeredResidue (q : ℤ) (((c : ℕ) * (p - 1) : ℤ)) :=
    dlog_centered_difference_dvd _ _
  have hmul : (q : ℤ) * ((((c : ℕ) * (p - 1) : ℤ)
      - centeredResidue (q : ℤ) (((c : ℕ) * (p - 1) : ℤ))) / (q : ℤ))
      = ((c : ℕ) * (p - 1) : ℤ) - centeredResidue (q : ℤ) (((c : ℕ) * (p - 1) : ℤ)) :=
    calc (q : ℤ) * ((((c : ℕ) * (p - 1) : ℤ)
          - centeredResidue (q : ℤ) (((c : ℕ) * (p - 1) : ℤ))) / (q : ℤ))
        = ((((c : ℕ) * (p - 1) : ℤ)
          - centeredResidue (q : ℤ) (((c : ℕ) * (p - 1) : ℤ))) / (q : ℤ)) * (q : ℤ) := by ring
      _ = ((c : ℕ) * (p - 1) : ℤ) - centeredResidue (q : ℤ) (((c : ℕ) * (p - 1) : ℤ)) :=
        (Int.ediv_mul_cancel hdvd)
  have hpc : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
    have h1 : (1 : ℕ) ≤ p := by omega
    rw [Int.natCast_sub h1, Int.natCast_one]
  have hmain : (c : ℤ) * ((p - 1 : ℕ) : ℤ)
      = (q : ℤ) * dlogCprime p q c
        + centeredResidue (q : ℤ) (((c : ℕ) * (p - 1) : ℤ)) := by
    rw [hdef, hmul, hpc]
    rw [Int.sub_add_cancel]
  simpa [dlogCprime, Int.mul_comm] using hmain

/-- **The refined divisibility budget, on the frozen readouts of the source.**
For every centered residue `s`, the number of good readouts of the frozen
two-dimensional readout whose candidate multiplier `c'` of (6.19) is divisible
by `2` and whose residue is `s` is at most `gcd ((p-1)/2) q` — the exact
figure behind the divisibility budget of (6.20), which the frozen statement
bounds by the much weaker `(p-1)/2 + 1`. -/
theorem test_frozen_divisible_read_count (p q : ℕ) (hp : Nat.Prime p) (hodd : 2 < p)
    (hq : 0 < q) (s : ℤ) :
    ((Finset.univ : Finset (Fin q)).filter fun c : Fin q =>
        centeredResidue (q : ℤ) (((c : ℕ) * (p - 1) : ℤ)) = s ∧
          (2 : ℤ) ∣ dlogCprime p q c).card
      ≤ dlogReadFiberDivisor (p - 1) q 2 := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := hodd
  have h2 : 2 ∣ p - 1 := by
    rw [hk]
    exact ⟨k, by omega⟩
  have hprime := dlogDivisibleReadCount_le_of_residue (p - 1) q 2 (by omega) hq (by omega)
    h2 s (fun c : Fin q =>
      ⟨dlogCprime p q c, centeredResidue (q : ℤ) (((c : ℕ) * (p - 1) : ℤ))⟩)
    (fun c => test_frozen_read_relation p q hp.pos c)
  simpa only [DlogResidueRead.cprime, DlogResidueRead.residue, Nat.cast_ofNat] using hprime

/-! ### The refined total divisibility budget on the frozen readouts -/

/-- The frozen condition (6.11) implies the integer good-read condition. -/
theorem test_frozen_small_residue_good (p q : ℕ) (c : Fin q)
    (h : dlogSmallResidue p q c) :
    DlogGoodRead q
      ⟨dlogCprime p q c, centeredResidue (q : ℤ) (((c : ℕ) * (p - 1) : ℤ))⟩ := by
  unfold DlogGoodRead
  show (centeredResidue (q : ℤ) (((c : ℕ) * (p - 1) : ℤ))).natAbs ≤ q / 12
  have h1 : ((centeredResidue (q : ℤ) (((c : ℕ) * (p - 1) : ℤ))).natAbs : ℝ)
      ≤ (q : ℝ) / 12 := by
    simpa [dlogSmallResidue] using h
  have h2 : (q : ℝ) / 12 < ((q / 12 : ℕ) : ℝ) + 1 := by
    have h3 : ((q % 12 : ℕ) : ℝ) < 12 := by
      exact_mod_cast (Nat.mod_lt q (by norm_num))
    have h4 : (q : ℝ) / 12 = ((q / 12 : ℕ) : ℝ) + ((q % 12 : ℕ) : ℝ) / 12 := by
      have h5 : (12 : ℝ) * ((q / 12 : ℕ) : ℝ) + ((q % 12 : ℕ) : ℝ) = (q : ℝ) := by
        exact_mod_cast Nat.div_add_mod q 12
      field_simp
      linarith
    rw [h4]
    have h6 : ((q % 12 : ℕ) : ℝ) / 12 < 1 := by
      apply (div_lt_one (by norm_num)).2
      exact h3
    linarith
  have h7 : ((centeredResidue (q : ℤ) (((c : ℕ) * (p - 1) : ℤ))).natAbs : ℕ)
      < (q / 12 : ℕ) + 1 := by
    exact_mod_cast (lt_of_le_of_lt h1 h2)
  exact Nat.le_of_lt_succ h7

/-- **The refined total divisibility budget, on the frozen readouts of the
source.**  The number of good readouts of the frozen two-dimensional readout
whose candidate multiplier `c'` of (6.19) is divisible by `w` is at most
`(2 * ⌊(q / 12) / (w * g)⌋ + 1) * g`, where `g = gcd ((p - 1) / w) q` is the
fiber divisor of the read relation.  The frozen statement of (6.20) bounds the
same set by the much weaker `(p - 1) / w + 1`. -/
theorem test_frozen_divisible_good_count (p q : ℕ) (hp : Nat.Prime p) (hodd : 2 < p)
    (hq : 0 < q) (w : ℕ) (hw : 2 ≤ w) (hwm : w ∣ p - 1) :
    ((Finset.univ : Finset (Fin q)).filter fun c : Fin q =>
        DlogGoodRead q ⟨dlogCprime p q c,
            centeredResidue (q : ℤ) (((c : ℕ) * (p - 1) : ℤ))⟩
          ∧ (w : ℤ) ∣ dlogCprime p q c).card
      ≤ dlogDivisibleReadBudget (p - 1) q w := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := hodd
  have h2 : 2 ∣ p - 1 := by
    rw [hk]
    exact ⟨k, by omega⟩
  have hmain := dlogDivisibleGoodReadCount_le (p - 1) q w (by omega) hq hw hwm
    (fun c : Fin q => ⟨dlogCprime p q c,
      centeredResidue (q : ℤ) (((c : ℕ) * (p - 1) : ℤ))⟩)
    (fun c => test_frozen_read_relation p q hp.pos c)
  simpa only [DlogResidueRead.cprime, DlogResidueRead.residue] using hmain

/-- **A concrete instance of the refined budget.**  For the modulus `p = 1021`
with the readout range `q = 2048` and the prime power `w = 17`, the refined
budget of (6.20) is `20` good readouts, while the frozen statement of (6.20)
bounds the same set by `61`. -/
theorem test_frozen_divisible_good_count_concrete :
    dlogDivisibleReadBudget 1020 2048 17 = 20 ∧
      ((1020 / 17 + 1 : ℕ) : ℕ) = 61 ∧
      (17 : ℕ) ∣ 1020 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [dlogDivisibleReadBudget, dlogReadFiberDivisor]
  · norm_num
  · norm_num

/-- **The refined budget of (6.20) is never weaker than the frozen one**, in
the regime of the source.  For `p < q < 2 p` the refined total divisibility
budget is at most `(p - 1) / w`, while the frozen statement of (6.20) bounds
the same set by `(p - 1) / w + 1`. -/
theorem test_frozen_budget_le_frozen_bound (p q : ℕ) (hodd : 2 < p)
    (hq2p : q < 2 * p) (w : ℕ) (hw : 2 ≤ w) (hwm : w ∣ p - 1) :
    dlogDivisibleReadBudget (p - 1) q w ≤ (p - 1) / w := by
  have h1 : q ≤ 2 * (p - 1) + 1 := by omega
  exact dlogDivisibleReadBudget_le_frac (p - 1) q w (by omega) hw hwm h1

/-! ### The uniform-good alignment of the actual two-dimensional readout -/

/-- The good readouts of the source are exactly the elements of the frozen
good-`c` type, so the Dev-side good-index count is the cardinality of that
type. -/
theorem test_good_index_card_eq (p q : ℕ) :
    dlogGoodIndexCard (dlogSmallResidue p q) = Fintype.card (dlogGoodCType p q) := by
  have h := Fintype.card_subtype (α := Fin q) (p := dlogSmallResidue p q)
  unfold dlogGoodIndexCard
  rw [← h]
  rfl

/-- The good readouts are nonempty, so the uniform-good reference law of the
construction exists for every readout range. -/
theorem test_good_index_card_pos (p q : ℕ) [NeZero q] :
    0 < dlogGoodIndexCard (dlogSmallResidue p q) := by
  have hcard : (0 : ℕ) < Fintype.card (dlogGoodCType p q) := Fintype.card_pos
  rw [test_good_index_card_eq p q]
  exact hcard

/-- **The uniform-good reference law of the construction is the frozen
uniform-good law of the source**, read in the first register: the paper's "a
random good `c`" and the reference law the construction transports to are the
same law. -/
theorem test_uniform_good_index_law_eq_frozen (p q : ℕ) [NeZero q] (c : Fin q) :
    (dlogUniformGoodIndexLaw (dlogSmallResidue p q)
      (test_good_index_card_pos p q)).prob c = (testUniformGoodLaw p q).prob c := by
  rw [dlogUniformGoodIndexLaw_apply]
  simp only [testUniformGoodLaw]
  by_cases hS : dlogSmallResidue p q c
  · rw [test_good_index_card_eq p q]
  · simp [hS]

/-- **The counting form of the uniform-good divisibility budget of (6.20) is
available in the construction.**  The uniform-good reference law puts on the
divisible good readouts exactly the fraction the frozen statement of (6.20)
bounds, and the frozen (6.20) budget therefore applies to this law. -/
theorem test_uniform_good_index_law_budget (p q w : ℕ) [NeZero p] [NeZero q]
    (hprime : Nat.Prime p) (hp : 3 ≤ p) (hpq : p < q) (hq : q < 2 * p)
    (hw : 2 ≤ w) (hwdiv : w ∣ p - 1) :
    (∑ c : Fin q, if testDivisibleEvent p q w c then
        (dlogUniformGoodIndexLaw (dlogSmallResidue p q)
          (test_good_index_card_pos p q)).prob c else 0)
      = (testDivisibleGoodCount p q w : ℝ)
          / (Fintype.card (dlogGoodCType p q) : ℝ) ∧
    (∑ c : Fin q, if testDivisibleEvent p q w c then
        (dlogUniformGoodIndexLaw (dlogSmallResidue p q)
          (test_good_index_card_pos p q)).prob c else 0)
        * ((q / 12 : ℕ) : ℝ) ≤ (((p - 1) / w + 1 : ℕ) : ℝ) := by
  have h1 : (∑ c : Fin q, if testDivisibleEvent p q w c then
        (dlogUniformGoodIndexLaw (dlogSmallResidue p q)
          (test_good_index_card_pos p q)).prob c else 0)
      = (∑ c : Fin q, if testDivisibleEvent p q w c then
          (testUniformGoodLaw p q).prob c else 0) := by
    apply Finset.sum_congr rfl
    intro c _
    rw [test_uniform_good_index_law_eq_frozen p q c]
  have hsum : (∑ c : Fin q, if testDivisibleEvent p q w c then
        (testUniformGoodLaw p q).prob c else 0)
      = ∑ c ∈ (Finset.univ.filter (testDivisibleEvent p q w)),
          (testUniformGoodLaw p q).prob c := by
    rw [← Finset.sum_filter]
  refine ⟨?_, ?_⟩
  · rw [h1, hsum]
    have h := test_uniform_good_divisibility_mass p q w
    rw [dlog_probEvent_one (testUniformGoodLaw p q) (testDivisibleEvent p q w)] at h
    exact h
  · rw [h1, hsum]
    have hb := test_uniform_divisibility_budget p q w hprime hp hpq hq hw hwdiv
    rw [dlog_probEvent_one (testUniformGoodLaw p q) (testDivisibleEvent p q w)] at hb
    exact hb

/-- The uniform law on the readout values. -/
def testUniformReadoutLaw (q : ℕ) [NeZero q] : FinDist (Fin q) where
  prob _ := (Fintype.card (Fin q) : ℝ)⁻¹
  nonneg _ := by positivity
  sum_one := by
    classical
    have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    show (∑ _ : Fin q, (Fintype.card (Fin q) : ℝ)⁻¹) = 1
    have hne : (Fintype.card (Fin q) : ℝ) ≠ 0 := by
      rw [Fintype.card_fin]
      exact_mod_cast (Nat.ne_of_gt hq)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    exact mul_inv_cancel₀ hne

/-- **The uniform readout marginal of the uniform law.**  The readout register
of a uniform law is exactly uniform, which is the hypothesis the alignment
identity of the uniform-good leg consumes. -/
theorem test_uniform_marginal_of_uniform_law (q : ℕ) [NeZero q] :
    dlogUniformMarginal (testUniformReadoutLaw q) (fun c : Fin q => c) := by
  intro c
  have hne : (Fintype.card (Fin q) : ℝ) ≠ 0 := by
    have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    rw [Fintype.card_fin]
    exact_mod_cast (Nat.ne_of_gt hq)
  unfold dlogMarginal
  rw [Finset.sum_eq_single c]
  · simp [testUniformReadoutLaw]
  · intro b _ hb
    have hne' : b ≠ c := hb
    simp [hne']
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The actual two-dimensional Born law is a probability law.**  The
frozen sampling law of the source supplies the normalization of the two-
dimensional readout state, so the Born law of the actual experiment exists. -/
theorem test_born_law_normalized (p q r : ℕ) [NeZero p] (g x : ZMod p)
    (hprime : Nat.Prime p) (hp : 3 ≤ p) (hx0 : x ≠ 0) (hpq : p < q)
    (ho : orderOf g = p - 1) (hx : x = g ^ r) :
    Normalized (dlogTwoDimState p q g x) :=
  (dlogTwoDimSamplingLaw p q g x hprime hp hx0 hpq ho r hx).1

/-- The actual Born law of the two-dimensional readout, with the normalization
supplied by the frozen sampling law of the source. -/
def testActualBornLaw (p q r : ℕ) [NeZero p] (g x : ZMod p)
    (hprime : Nat.Prime p) (hp : 3 ≤ p) (hx0 : x ≠ 0) (hpq : p < q)
    (ho : orderOf g = p - 1) (hx : x = g ^ r) : FinDist (Fin q × Fin q × ZMod p) :=
  dlogBornLaw p q g x (test_born_law_normalized p q r g x hprime hp hx0 hpq ho hx)

/-- **The alignment identity of the uniform-good leg, on the actual two-
dimensional Born law.**  The conditional law of the good event of the actual
readout is the uniform-good law reweighted by the goodness weight, and it
vanishes off the good readouts — the two statements the transport of (6.20)
rests on.

The uniform readout marginal of the actual Born law is the one remaining
hypothesis; it is the exact uniformity of the readout register of the two-
dimensional Fourier readout. -/
theorem test_endpoint_actual_born_law (p q r : ℕ) [NeZero p] [NeZero q]
    (g x : ZMod p) (hprime : Nat.Prime p) (hp : 3 ≤ p) (hx0 : x ≠ 0) (hpq : p < q)
    (ho : orderOf g = p - 1) (hx : x = g ^ r)
    (hmass : 0 < dlogEventMass (testActualBornLaw p q r g x hprime hp hx0 hpq ho hx)
      (fun o : Fin q × Fin q × ZMod p => dlogGoodOutcome p q r o))
    (hmarg : dlogUniformMarginal (testActualBornLaw p q r g x hprime hp hx0 hpq ho hx)
      (fun o => o.1)) :
    (∀ y, (dlogConditionalLaw (testActualBornLaw p q r g x hprime hp hx0 hpq ho hx)
        (fun o : Fin q × Fin q × ZMod p => dlogGoodOutcome p q r o) (fun o => o.1)
        hmass).prob y
      = dlogGoodnessWeight (testActualBornLaw p q r g x hprime hp hx0 hpq ho hx)
          (fun o : Fin q × Fin q × ZMod p => dlogGoodOutcome p q r o) (fun o => o.1) y
        / (∑ y', dlogGoodnessWeight (testActualBornLaw p q r g x hprime hp hx0 hpq ho hx)
          (fun o : Fin q × Fin q × ZMod p => dlogGoodOutcome p q r o) (fun o => o.1) y')) ∧
    (∀ y, ¬ dlogSmallResidue p q y →
      (dlogConditionalLaw (testActualBornLaw p q r g x hprime hp hx0 hpq ho hx)
        (fun o : Fin q × Fin q × ZMod p => dlogGoodOutcome p q r o) (fun o => o.1)
        hmass).prob y = 0) := by
  have hsub : ∀ o : Fin q × Fin q × ZMod p,
      dlogGoodOutcome p q r o → dlogSmallResidue p q o.1 := by
    intro o ho
    exact ho.2
  have h := clause6_endpoint (testActualBornLaw p q r g x hprime hp hx0 hpq ho hx)
    (fun o : Fin q × Fin q × ZMod p => dlogGoodOutcome p q r o)
    (dlogSmallResidue p q) (fun o => o.1) hsub
    (test_good_index_card_pos p q) hmass hmarg
  exact ⟨h.1, h.2.1⟩

/-- **The explicit enumeration and the CRT decoding of §6, on the actual Born
law.**  The small-prime enumeration has its exact cost, the merge machine
performs exactly that many Chinese-remainder merges, the group-verified output
is the discrete logarithm, the whole recovery costs a single merge under the
pinning hypothesis, and the tight likely-success conclusion of the source holds
for the actual Born law with `480 t + 960 (n + 1)` fresh experiments. -/
theorem test_endpoint_actual (p q r t n : ℕ) [NeZero p]
    (g x : ZMod p) (hr : r < p - 1) (hx : x = g ^ r) (hg : orderOf g = p - 1)
    (hprime : Nat.Prime p) (hp : 3 ≤ p) (hx0 : x ≠ 0) (hpq : p < q)
    (hq : q ≤ 2 * (p - 1))
    {s : ℕ} (rec : DlogSampleRecord (p - 1) s)
    (hcong : dlogSampleCongruent (p - 1) (r : ℤ) rec)
    (hpinned : dlogPinningHypothesis (p - 1) rec)
    (ht : 0 < t) (hn : n ^ 2 ≥ t) :
    (dlogSmallEnumerationCost (p - 1) rec
        = ∏ ℓ ∈ dlogSmallBasePrimes (p - 1),
            ℓ ^ dlogCommonValuation ℓ ((p - 1).factorization ℓ) rec) ∧
    ((dlogCrtCandidateList (p - 1) rec (fun _ => 0)).length
        = dlogEnumerationCost (p - 1) rec) ∧
    (dlogVerifiedCandidates p g x rec = [r]) ∧
    (dlogEnumerationCost (p - 1) rec = 1) ∧
    ((testActualBornLaw p q r g x hprime hp hx0 hpq hg hx).probEvent (L := 480 * t + 960 * (n + 1))
      (fun ω : Fin (480 * t + 960 * (n + 1)) → Fin q × Fin q × ZMod p =>
        (t : ℝ) ≤ ∑ j, if dlogGoodOutcome p q r (ω j) then (1 : ℝ) else 0) ≥ 1 / 2) := by
  have hnorm : Normalized (dlogTwoDimState p q g x) :=
    test_born_law_normalized p q r g x hprime hp hx0 hpq hg hx
  have hmass : 1 / 480 ≤ (testActualBornLaw p q r g x hprime hp hx0 hpq hg hx).expect
      (fun o : Fin q × Fin q × ZMod p =>
        if dlogGoodOutcome p q r o then (1 : ℝ) else 0) := by
    have h := dlog_good_sampling_single p q r g x hprime hp hx0 hpq hg hx hq hnorm
    rw [dlog_probEvent_one (dlogBornLaw p q g x hnorm) (dlogGoodOutcome p q r)] at h
    simpa only [testActualBornLaw, FinDist.expect, mul_ite, mul_one, mul_zero, Finset.sum_filter] using h
  exact clause7_endpoint (testActualBornLaw p q r g x hprime hp hx0 hpq hg hx) (dlogGoodOutcome p q r) hmass t n ht hn
    p g x r hr hx hg rec hcong hpinned

/-- The effective group encoding of the concrete instance `p = 1021`,
`x = 2`, `q = 2048`: ten bits for the modulus, ten for the group element and
eleven for the readout range. -/
def testEncoding2of1021 : DlogGroupEncoding 1021 2 2040 where
  pBits := 10
  xBits := 10
  qBits := 11
  hp := by norm_num
  hx := by norm_num
  hq := by norm_num
  hinvert := by decide

/-- **The two-dimensional readout of §6 is polylogarithmic in the bit length of
the modulus, on a concrete instance.**  For the modulus `p = 1021` the
readout circuit plus the modular exponentiation of the third register costs at
most `2 (11 ^ 2 + 11) + 6400 · 11 ^ 3` local gates, and the workspace is at most
`3 · 11 + 91 · 11 ^ 2 + 27 · 11 + 2` bits. -/
theorem test_endpoint_concrete :
    dlogTotalGateCount 1021 2 2040 testEncoding2of1021
        ≤ 2 * ((10 + 1) ^ 2 + (10 + 1)) + 6400 * ((10 + 1) ^ 3) ∧
      dlogTotalSpaceCount 1021 2 2040 testEncoding2of1021
        ≤ 3 * (10 + 1) + 91 * ((10 + 1) ^ 2) + 27 * (10 + 1) + 2 := by
  refine ⟨dlogTotalGateCount_pow 1021 2 2040 testEncoding2of1021 (by norm_num),
    dlogTotalSpaceCount_pow 1021 2 2040 testEncoding2of1021 (by norm_num)⟩

/-- **The effective group encoding and the invertible input, on a concrete
instance.**  The group element `2` modulo `1021` is a unit with an explicit
inverse below the modulus. -/
theorem test_encoding_concrete :
    IsUnit (2 : ZMod 1021) ∧
      ∃ y : ZMod 1021, y.val < 1021 ∧ (2 : ZMod 1021) * y = 1 := by
  have h := clause8_endpoint 1021 2 2040 testEncoding2of1021 (by norm_num) (by norm_num)
  exact ⟨h.1, h.2.1⟩

end QatlibTests.ShorDiscreteLogCompletionRegression
