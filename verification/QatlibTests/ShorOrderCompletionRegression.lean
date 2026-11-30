/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.FourierRecovery.ModularFourier.ShorOrder
public import Qatlib.Concepts.FourierRecovery.ModularFourier.ShorOrderRefined

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.HspRecovery.CyclicRecovery
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Concepts.FourierRecovery.ModularFourier
open Qatlib.Concepts.FourierRecovery.ModularFourier.ShorOrder
open Qatlib.Concepts.PeriodSampling.OrderRecovery

/-!
# Strict regression for the Concepts-ORDER-SHOR construction

This module exercises the *actual* objects of
`Qatlib.Concepts.PeriodSampling.OrderRecovery.ShorOrderDefs` on concrete
inputs — the classical preprocessing program, the perfect-power scan, the
attempt ledger, the factorization recursion, the original clock window and the
conditional Born law — and it also pins the *negative* cases that the
specification must not over-claim.

The five goal endpoints are re-checked here, so that a regression failure
localises the broken limb.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace QatlibTests.ShorOrderCompletionRegression

/-! ### §0. Kernel-evaluation bridges

`intRoot` goes through `Nat.find`, whose well-founded reduction the kernel
cannot unfold, so plain `decide` cannot evaluate the perfect-power program
once the exponent scan leaves the trivially excluded inputs.  The two bridges
below re-route the concrete regression examples through the characterizing
theorems of the model; every check stays kernel-only. -/

/-- Pin `intRoot` on a concrete input from its characterizing bounds. -/
theorem intRoot_eq_of_bounds {e N r : ℕ} (he : 1 ≤ e)
    (hle : r ^ e ≤ N) (hgt : N < (r + 1) ^ e) : intRoot e N = r := by
  have h1 := intRoot_pow_le e N he
  have h2 := intRoot_succ_pow_gt e N he
  rcases lt_trichotomy (intRoot e N) r with hlt | heq | hgt'
  · have hp := pow_le_pow_of_le_base (intRoot e N + 1) r e (by omega)
    omega
  · exact heq
  · have hp := pow_le_pow_of_le_base (r + 1) (intRoot e N) e (by omega)
    omega

/-- Definitional membership characterization of the exponent scan. -/
theorem mem_perfectPowerCandidates_iff {N e : ℕ} :
    e ∈ perfectPowerCandidates N ↔
      e < orderBitLength N + 1 ∧ 2 ≤ e ∧ 2 ≤ intRoot e N ∧ intRoot e N ^ e = N := by
  simp [perfectPowerCandidates, Finset.mem_filter, Finset.mem_range]

/-! ### §1. The classical preprocessing program -/

/-- The even branch fires exactly on the even moduli of size at least four. -/
example : evenDivisor 4 = some 2 := by decide
example : evenDivisor 12 = some 2 := by decide
example : evenDivisor 15 = none := by decide
example : evenDivisor 2 = none := by decide
example : evenDivisor 0 = none := by decide

/-- The even branch really returns a proper divisor. -/
example : (evenDivisor 12).isSome := by decide
example : ∀ d, evenDivisor 12 = some d → 1 < d ∧ d < 12 ∧ d ∣ 12 :=
  fun d h => evenDivisor_sound 12 d h

/-- The perfect-power scan finds *every* root of a perfect power. -/
example : 4 ∈ perfectPowerDivisors 16 :=
  mem_perfectPowerDivisors 16 4 2 (by omega) (by omega) (by decide)
example : 2 ∈ perfectPowerDivisors 16 :=
  mem_perfectPowerDivisors 16 2 4 (by omega) (by omega) (by decide)
example : 8 ∈ perfectPowerDivisors 64 :=
  mem_perfectPowerDivisors 64 8 2 (by omega) (by omega) (by decide)
example : 4 ∈ perfectPowerDivisors 64 :=
  mem_perfectPowerDivisors 64 4 3 (by omega) (by omega) (by decide)
example : 2 ∈ perfectPowerDivisors 64 :=
  mem_perfectPowerDivisors 64 2 6 (by omega) (by omega) (by decide)
example : 3 ∈ perfectPowerDivisors 27 :=
  mem_perfectPowerDivisors 27 3 3 (by omega) (by omega) (by decide)
example : 9 ∈ perfectPowerDivisors 81 :=
  mem_perfectPowerDivisors 81 9 2 (by omega) (by omega) (by decide)
example : 3 ∈ perfectPowerDivisors 81 :=
  mem_perfectPowerDivisors 81 3 4 (by omega) (by omega) (by decide)

/-- A prime and a non-perfect-power composite have no perfect-power divisor. -/
example : ¬ (2 ∈ perfectPowerDivisors 17) := by
  intro h
  have h2 := (perfectPowerDivisors_sound 17 2 h).2.2
  omega
example : ¬ (3 ∈ perfectPowerDivisors 15) := by
  have hb : orderBitLength 15 + 1 = 5 := by decide
  intro h
  rw [perfectPowerDivisors, Finset.mem_image] at h
  obtain ⟨e, he, hr⟩ := h
  rw [mem_perfectPowerCandidates_iff, hb] at he
  obtain ⟨he5, he2, _, hpow⟩ := he
  interval_cases e
  · have hp : intRoot 2 15 = 3 := intRoot_eq_of_bounds (by omega) (by decide) (by decide)
    rw [hp] at hpow
    exact absurd hpow (by decide)
  · have hp : intRoot 3 15 = 2 := intRoot_eq_of_bounds (by omega) (by decide) (by decide)
    rw [hp] at hr
    exact absurd hr (by decide)
  · have hp : intRoot 4 15 = 1 := intRoot_eq_of_bounds (by omega) (by decide) (by decide)
    rw [hp] at hr
    exact absurd hr (by decide)
example : (perfectPowerDivisors 1).card = 0 := by decide

/-- The perfect-power branch returns a proper divisor. -/
example : ∀ d, perfectPowerDivisor 16 = some d → 1 < d ∧ d < 16 ∧ d ∣ 16 :=
  fun d h => perfectPowerDivisor_sound 16 d h

/-- The preprocessing verdict on concrete moduli. -/
example : preprocess 12 = PreprocessVerdict.even 2 := by decide
example : preprocess 16 = PreprocessVerdict.even 2 := by decide
example : preprocess 27 = PreprocessVerdict.perfectPower 3 := by
  have hb : orderBitLength 27 + 1 = 6 := by decide
  have hp3 : intRoot 3 27 = 3 := intRoot_eq_of_bounds (by omega) (by decide) (by decide)
  have hc : perfectPowerCandidates 27 = {3} := by
    refine le_antisymm ?_ ?_
    · intro e he
      rw [mem_perfectPowerCandidates_iff, hb] at he
      obtain ⟨he5, he2, hr2, hpow⟩ := he
      interval_cases e
      · have hp : intRoot 2 27 = 5 := intRoot_eq_of_bounds (by omega) (by decide) (by decide)
        rw [hp] at hpow
        exact absurd hpow (by decide)
      · exact Finset.mem_singleton.mpr rfl
      · have hp : intRoot 4 27 = 2 := intRoot_eq_of_bounds (by omega) (by decide) (by decide)
        rw [hp] at hpow
        exact absurd hpow (by decide)
      · have hp : intRoot 5 27 = 1 := intRoot_eq_of_bounds (by omega) (by decide) (by decide)
        rw [hp] at hr2
        omega
    · intro e he
      rw [Finset.mem_singleton] at he
      subst he
      refine mem_perfectPowerCandidates_iff.mpr ⟨by omega, by omega, ?_, ?_⟩
      · rw [hp3]
        omega
      · rw [hp3]
        decide
  have hexp : perfectPowerExponent 27 = some 3 := by
    simp only [perfectPowerExponent, hc]
    split
    · exact absurd ‹_› (by decide)
    · congr 1
  have hdiv : perfectPowerDivisor 27 = some 3 := by
    simp only [perfectPowerDivisor, hexp]
    show some (intRoot 3 27) = some 3
    rw [hp3]
  simp [preprocess, evenDivisor, hdiv]
example : preprocess 81 = PreprocessVerdict.perfectPower 9 := by
  have hb : orderBitLength 81 + 1 = 8 := by decide
  have hp2 : intRoot 2 81 = 9 := intRoot_eq_of_bounds (by omega) (by decide) (by decide)
  have hp4 : intRoot 4 81 = 3 := intRoot_eq_of_bounds (by omega) (by decide) (by decide)
  have hc : perfectPowerCandidates 81 = {2, 4} := by
    refine le_antisymm ?_ ?_
    · intro e he
      rw [mem_perfectPowerCandidates_iff, hb] at he
      obtain ⟨he5, he2, hr2, hpow⟩ := he
      interval_cases e
      · simp
      · have hp : intRoot 3 81 = 4 := intRoot_eq_of_bounds (by omega) (by decide) (by decide)
        rw [hp] at hpow
        exact absurd hpow (by decide)
      · simp
      · have hp : intRoot 5 81 = 2 := intRoot_eq_of_bounds (by omega) (by decide) (by decide)
        rw [hp] at hpow
        exact absurd hpow (by decide)
      · have hp : intRoot 6 81 = 2 := intRoot_eq_of_bounds (by omega) (by decide) (by decide)
        rw [hp] at hpow
        exact absurd hpow (by decide)
      · have hp : intRoot 7 81 = 1 := intRoot_eq_of_bounds (by omega) (by decide) (by decide)
        rw [hp] at hr2
        omega
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · refine mem_perfectPowerCandidates_iff.mpr ⟨by omega, by omega, ?_, ?_⟩
        · rw [hp2]
          omega
        · rw [hp2]
          decide
      · refine mem_perfectPowerCandidates_iff.mpr ⟨by omega, by omega, ?_, ?_⟩
        · rw [hp4]
          omega
        · rw [hp4]
          decide
  have hexp : perfectPowerExponent 81 = some 2 := by
    simp only [perfectPowerExponent, hc]
    split
    · exact absurd ‹_› (by decide)
    · congr 1
  have hdiv : perfectPowerDivisor 81 = some 9 := by
    simp only [perfectPowerDivisor, hexp]
    show some (intRoot 2 81) = some 9
    rw [hp2]
  simp [preprocess, evenDivisor, hdiv]
example : preprocess 15 = PreprocessVerdict.residue := by
  have hb : orderBitLength 15 + 1 = 5 := by decide
  have hc : perfectPowerCandidates 15 = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr ?_
    intro e he
    rw [mem_perfectPowerCandidates_iff, hb] at he
    obtain ⟨he5, he2, hr2, hpow⟩ := he
    interval_cases e
    · have hp : intRoot 2 15 = 3 := intRoot_eq_of_bounds (by omega) (by decide) (by decide)
      rw [hp] at hpow
      exact absurd hpow (by decide)
    · have hp : intRoot 3 15 = 2 := intRoot_eq_of_bounds (by omega) (by decide) (by decide)
      rw [hp] at hpow
      exact absurd hpow (by decide)
    · have hp : intRoot 4 15 = 1 := intRoot_eq_of_bounds (by omega) (by decide) (by decide)
      rw [hp] at hr2
      omega
  have hexp : perfectPowerExponent 15 = none := by
    simp only [perfectPowerExponent, hc]
    simp
  have hdiv : perfectPowerDivisor 15 = none := by
    simp only [perfectPowerDivisor, hexp]
    rfl
  simp [preprocess, evenDivisor, hdiv]
example : preprocess 17 = PreprocessVerdict.residue := by
  have hb : orderBitLength 17 + 1 = 6 := by decide
  have hc : perfectPowerCandidates 17 = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr ?_
    intro e he
    rw [mem_perfectPowerCandidates_iff, hb] at he
    obtain ⟨he5, he2, hr2, hpow⟩ := he
    interval_cases e
    · have hp : intRoot 2 17 = 4 := intRoot_eq_of_bounds (by omega) (by decide) (by decide)
      rw [hp] at hpow
      exact absurd hpow (by decide)
    · have hp : intRoot 3 17 = 2 := intRoot_eq_of_bounds (by omega) (by decide) (by decide)
      rw [hp] at hpow
      exact absurd hpow (by decide)
    · have hp : intRoot 4 17 = 2 := intRoot_eq_of_bounds (by omega) (by decide) (by decide)
      rw [hp] at hpow
      exact absurd hpow (by decide)
    · have hp : intRoot 5 17 = 1 := intRoot_eq_of_bounds (by omega) (by decide) (by decide)
      rw [hp] at hr2
      omega
  have hexp : perfectPowerExponent 17 = none := by
    simp only [perfectPowerExponent, hc]
    simp
  have hdiv : perfectPowerDivisor 17 = none := by
    simp only [perfectPowerDivisor, hexp]
    rfl
  simp [preprocess, evenDivisor, hdiv]

/-! ### §2. The repaired polylogarithmic resource template -/

/-- The repaired template dominates the bit length. -/
example : PolyLogDominates 1 4 15 := polyLogDominates 1 4 15 (by decide) (by decide)
example : PolyLogDominates 1 4 1024 := polyLogDominates 1 4 1024 (by decide) (by decide)
example : PolyLogDominates 3 2 15 := polyLogDominates 3 2 15 (by decide) (by decide)

/-- The repair is a repair: the *unrepaired* template at degree zero does not
dominate the bit length, which is exactly the defect this package fixes. -/
example : ¬ PolyLogDominates 1 0 15 := by
  intro h
  exact absurd h.2.1 (by omega)
example : ¬ PolyLogDominates 0 4 15 := by
  intro h
  exact absurd h.1 (by omega)

/-- The preprocessing is charged in polylogarithmic time. -/
example : preprocessBitCost 15 ≤ polyLogBound 1 4 15 := by decide
example : preprocessBitCost 1024 ≤ polyLogBound 1 4 1024 := by decide
example : preprocessBitCost 15 ≤ polyLogBound 1 4 15 := preprocessBitCost_le 15

/-! ### §3. The primality layer -/

/-- A certified proper divisor refutes primality. -/
example : CompositeCertificate 15 3 :=
  ⟨by omega, by omega, by decide⟩
example : ¬ Nat.Prime 15 := by decide
example : ∀ N d, CompositeCertificate N d → ¬ Nat.Prime N := compositeCertificate_imp_notPrime

/-- The prime direction: Fermat's test holds on a prime modulus. -/
example : PrimeDirectionWitness 7 (1 : (ZMod 7)ˣ) :=
  primeDirectionWitness_of_prime 7 (by decide) (1 : (ZMod 7)ˣ)
example : PrimeDirectionWitness 101 (1 : (ZMod 101)ˣ) :=
  primeDirectionWitness_of_prime 101 (by decide) (1 : (ZMod 101)ˣ)

/-! ### §4. The attempt ledger -/

/-- The per-attempt ledger pays the printed query and gate counts of the
modular-order circuit, twice (two fresh modular-QPE records). -/
example : (attemptLedgerBound 15 256 8).queries = 2 * (256 * 255 / 2) := by decide
example : (attemptLedgerBound 15 256 8).gates = 2 * (256 * 255 + 2) := by decide
example : (rejectedLedger 8).bits = 8 := by decide
example : (rejectedLedger 8).queries = 0 := by decide

/-- The local QFT pays the printed gate count of Shor 1997 §4. -/
example : localQftGateCount 4 = 4 + 4 * 3 / 2 + 2 := by decide
example : localQftGateCount 8 = 8 + 8 * 7 / 2 + 4 := by decide

/-- The Euclidean gcd program computes the gcd within the Lamé bound. -/
example : (euclidCounted 1071 462).1 = 21 := by decide
example : (euclidCounted 1071 462).2 ≤ 462 := by decide

/-! ### §5. The factorization recursion -/

/-- A split program that answers every composite modulus up to `15` with a
certified proper divisor, exactly as the factoring programs would. -/
def splitSmall : ∀ n : ℕ, Option (ProperDivisor n) := fun n =>
  if h : n = 15 then some ⟨3, by omega⟩
  else if h : n = 12 then some ⟨2, by omega⟩
  else if h : n = 10 then some ⟨2, by omega⟩
  else if h : n = 9 then some ⟨3, by omega⟩
  else if h : n = 8 then some ⟨2, by omega⟩
  else if h : n = 6 then some ⟨2, by omega⟩
  else if h : n = 4 then some ⟨2, by omega⟩
  else if h : n = 14 then some ⟨2, by omega⟩
  else none

/-- The recursion really splits `15 = 3 · 5` and produces the prime leaves. -/
example : (factorTreeOf splitSmall 15).leaves = [3, 5] := by decide
example : (factorTreeOf splitSmall 15).leavesProduct = 15 := by decide
example : (factorTreeOf splitSmall 15).root = 15 := by decide
example : (factorTreeOf splitSmall 12).leaves = [2, 2, 3] := by decide
example : (factorTreeOf splitSmall 12).leavesProduct = 12 := by decide
example : (factorTreeOf splitSmall 9).leaves = [3, 3] := by decide

/-- The recursion is complete: the leaves multiply back and are prime. -/
example : (factorTreeOf splitSmall 15).complete := by
  refine factorTreeOf_complete splitSmall 15 ?_
  decide

/-- Diagnostics of the integer-root scan. -/
example : intRoot 2 16 = 4 :=
  intRoot_eq_of_bounds (by omega) (by decide) (by decide)
example : (perfectPowerDivisors 16).card = 2 := by
  have hb : orderBitLength 16 + 1 = 6 := by decide
  have hsub : perfectPowerDivisors 16 ⊆ {4, 2} := by
    intro d hd
    rw [perfectPowerDivisors, Finset.mem_image] at hd
    obtain ⟨e, he, hr⟩ := hd
    rw [mem_perfectPowerCandidates_iff, hb] at he
    obtain ⟨he5, he2, hr2, hpow⟩ := he
    interval_cases e
    · have hp : intRoot 2 16 = 4 := intRoot_eq_of_bounds (by omega) (by decide) (by decide)
      rw [hp] at hr
      simp [hr]
    · have hp : intRoot 3 16 = 2 := intRoot_eq_of_bounds (by omega) (by decide) (by decide)
      rw [hp] at hpow
      exact absurd hpow (by decide)
    · have hp : intRoot 4 16 = 2 := intRoot_eq_of_bounds (by omega) (by decide) (by decide)
      rw [hp] at hr
      simp [hr]
    · have hp : intRoot 5 16 = 1 := intRoot_eq_of_bounds (by omega) (by decide) (by decide)
      rw [hp] at hr2
      omega
  have hsup : {4, 2} ⊆ perfectPowerDivisors 16 := by
    intro d hd
    fin_cases hd
    · exact mem_perfectPowerDivisors 16 4 2 (by omega) (by omega) (by decide)
    · exact mem_perfectPowerDivisors 16 2 4 (by omega) (by omega) (by decide)
  have heq : perfectPowerDivisors 16 = {4, 2} := le_antisymm hsub hsup
  rw [heq]
  decide

/-- A prime modulus is a leaf: no certificate exists for it. -/
example : (factorTreeOf splitSmall 17).leaves = [17] := by decide

/-! ### §6. The original clock window and the conditional law -/

/-- Shor's original printed window is available for every modulus. -/
example : ∃ q, OriginalClockWindow 15 q := originalClockWindow_exists 15 (by decide)
example : ∃ q, OriginalClockWindow 1024 q := originalClockWindow_exists 1024 (by decide)

/-- The good event of the order-finding run has positive Born mass, so the
conditional law given the good event exists and puts no mass outside the good
event. -/
example (N M : ℕ) [NeZero N] (a : (ZMod N)ˣ) (hM : 0 < M)
    (hpos : 0 < orderGoodMass N M a hM) (y : Fin M)
    (hy : ¬ OrderGoodEvent N M a y) :
    (orderConditionalLaw N M a hM hpos).prob y = 0 :=
  orderConditionalLaw_prob_eq_zero N M a hM hpos y hy

/-! ### §7. The five goal endpoints -/

example : clause2_endpoint := Qatlib.Concepts.FourierRecovery.ModularFourier.ShorOrder.clause2_endpoint_holds
example : clause3_endpoint := Qatlib.Concepts.FourierRecovery.ModularFourier.ShorOrder.clause3_endpoint_holds
example : clause4_endpoint := Qatlib.Concepts.FourierRecovery.ModularFourier.ShorOrder.clause4_endpoint_holds
example : clause5_endpoint := Qatlib.Concepts.FourierRecovery.ModularFourier.ShorOrder.clause5_endpoint_holds
example : clause6_endpoint := Qatlib.Concepts.FourierRecovery.ModularFourier.ShorOrder.clause6_endpoint_holds

end QatlibTests.ShorOrderCompletionRegression
/-! ## The new package: the primality screen, the step costs, the receipt and
the compact encoding

The consumers below run the *actual* objects of the new package: the Fermat
screen on a prime and on a composite, the polylogarithmic ledgers, the
first-success receipt and the compact encoding. -/

namespace Tests.ShorOrderCompletionRegression.New

open Matrix
open QatlibTests.ShorOrderCompletionRegression
open scoped Classical BigOperators ComplexConjugate ENNReal

/-- The Fermat screen never refuses a prime. -/
example (N : ℕ) [NeZero N] (hp : Nat.Prime N) (a : (ZMod N)ˣ) :
    shorFermatScreen N a = true :=
  shorFermatScreen_never_refuses_prime N hp a

/-- The Fermat screen refuses the composite `4`. -/
example : shorFermatScreen 4 shorUnitThree = false :=
  shorFermatScreen_refuses_composite

/-- The screen's bit cost is polylogarithmic in `N`. -/
example (N : ℕ) : shorFermatScreenBitCost N ≤ polyLogBound 1 6 N :=
  shorFermatScreenBitCost_le_polyLog N

/-- The square-and-multiply modular exponentiation's bit cost is
polylogarithmic in `N`. -/
example (N : ℕ) : shorModExpBitCost N ≤ polyLogBound 1 6 N :=
  shorModExpBitCost_le_polyLog N

/-- The continued-fraction decoder's bit cost is the exact ledger of its
steps. -/
example (N : ℕ) :
    shorCfBitCost N = (N + 1) * euclidStepBound (orderBitLength N) * orderBitLength N :=
  shorCfBitCost_eq N

/-- Every finite group admits the compact encoding. -/
example : HasCompactEncoding (Fin 3) := hasCompactEncoding_of_fintype (Fin 3)

/-- The compact width of an orbit group of order `m` fits `m` into the
minimal-width bit records. -/
example (m : ℕ) (hm : m ≠ 0) : m ≤ 2 ^ shorCompactWidth m :=
  compactRecordWidth_bound m hm

/-- The Abelian Stabilizer Problem cost depends on the order of the orbit
group alone. -/
example (m : ℕ) (hm : m ≠ 0) : shorAspUniformCost m = m * (shorCompactWidth m + 1) := rfl

/-! The goal endpoints of the new package, and their axiom closures. -/
#print axioms Qatlib.Concepts.FourierRecovery.ModularFourier.clause9_endpoint_holds
#print axioms Qatlib.Concepts.FourierRecovery.ModularFourier.thresholdGoal_endpoint_holds
#print axioms Qatlib.Concepts.FourierRecovery.ModularFourier.clause11_endpoint_holds
#print axioms Qatlib.Concepts.FourierRecovery.ModularFourier.clause12_endpoint_holds
#print axioms Qatlib.Concepts.FourierRecovery.ModularFourier.clause13_endpoint_holds

end Tests.ShorOrderCompletionRegression.New
