/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.HspRecovery.Reduction.BooleanGaussianDecoder
public import Qatlib.Concepts.HspRecovery.Reduction.BooleanSimonSampling
public import Qatlib.Concepts.HspRecovery.Reduction.CountedSimonDecoder
public import Qatlib.Concepts.PauliClifford.ExactRank.BooleanCharacters
public import Qatlib.Concepts.WalshMoment.Forrelation.BooleanHadamardCoordinates
public import Qatlib.Foundations.PureStateMath.Qubit
public import Qatlib.Papers.SpacetimeLB26.ScalarSupport.Defs
public import Qatlib.Papers.QPowerSimon97.Recovery.NativeRetryConstruction
public import Qatlib.Papers.QPowerSimon97.Recovery.NativeRetryConstructionAmplification
public import Qatlib.Papers.QPowerSimon97.Recovery.NativeRetryConstructionAssembly
public import Qatlib.Papers.QPowerSimon97.Recovery.NativeRetryConstrClassicalMachine
public import Qatlib.Papers.QPowerSimon97.Recovery.NativeRetryConstructionExperiment
public import Qatlib.Papers.QPowerSimon97.Recovery.NativeRetryConstructionOracle

@[expose] public section


namespace QatlibTests.SimonMachineCompletionCoreRegression

open Qatlib.Concepts.QspSimulation.Achievability.HasRealParity
open Qatlib.Concepts.StoppingCore.BranchCostCore
open Qatlib.Papers.QPowerSimon97.Recovery
open Qatlib.Papers.QPowerSimon97.Recovery.SimonQueryTree
open Qatlib.Concepts.HspRecovery.BackendAudit
open Qatlib.Concepts.WalkFind.UniformThree.FiniteAbelian
open Qatlib.Concepts.HspRecovery.Distinguisher
/-! Strict consumer for the native retry construction of
`Qatlib.Papers.QPowerSimon97.Recovery`.

This file is the strict closure anchor that the root aggregate
`QatlibTests` already loads, so the new module enters the whole-project
import closure and the whole-project axiom audit through it.
open Qatlib.Concepts.HspRecovery.ReductionCore
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Concepts.WalshMoment.Forrelation
open Qatlib.Papers.SpacetimeLB26.ScalarSupport


It consumes the construction in three ways:

* the two contracts `clause4_complete` and `clause5_complete` themselves;
* concrete Simon data (a two-bit two-to-one oracle, its period, and a concrete
  Gaussian record read in both register and character coordinates) pushed
  through the Phase A binary machine — serialization, comparison, decoding —
  and through the declared resource ledger;
* the failure and degenerate branches of that machine: a record with no
  candidate, a record with only the degenerate zero secret, and a rejected
  verification candidate.

The local `SimonStandardModelBridge`/`SimonTwoSidedAmplification` aliases below restate the two contract statements; the
examples check that the native construction discharges them. Serializer/comparison
step fields and the decoder gate charge are assigned quantities; the
echelon program has the actual instrumented `bitOps` count. No classical
oracle implementation realizes `Tf`, and the fixed-record ledger product is
not a complete retry path's expected bit-time. Import wiring is not
mathematical completion evidence. -/
set_option autoImplicit false
noncomputable section

namespace Tests.SimonNativeRetryConstruction

open Qatlib.Concepts.AbelianDecoders.SimonDecoding Qatlib.Concepts.HspRecovery.BackendAudit Qatlib.Concepts.WalkFind.UniformThree.FiniteAbelian Qatlib.Concepts.HspRecovery.Distinguisher
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.QPowerSimon97.Recovery.NativeRetryConstruction
open scoped ENNReal

/-! ## The two contracts -/

/-- `SimonStandardModelBridge` at the consumer: the standard-model bridge contract. -/
def SimonStandardModelBridge : Prop := Qatlib.Papers.QPowerSimon97.Recovery.Clause4StandardModelBridge

example : SimonStandardModelBridge := Qatlib.Papers.QPowerSimon97.Recovery.clause4_complete
#print axioms Qatlib.Papers.QPowerSimon97.Recovery.clause4_complete

/-- `SimonTwoSidedAmplification` at the consumer: two-sided negligible-error amplification with the
Theorem 3.3 random-oracle separation. -/
def SimonTwoSidedAmplification : Prop := Qatlib.Papers.QPowerSimon97.Recovery.Clause5TwoSidedAmplification

example : SimonTwoSidedAmplification := Qatlib.Papers.QPowerSimon97.Recovery.NativeRetryConstruction.clause5_complete
#print axioms Qatlib.Papers.QPowerSimon97.Recovery.NativeRetryConstruction.clause5_complete

/-! ## Concrete Simon data -/

/-- The two-bit Simon oracle: the first output bit is the function value and
the second input bit is the period, so `f` is exactly two-to-one. -/
def simonTwoBitOracle : Qatlib.Concepts.PauliClifford.ExactRank.BooleanVec 2 → Qatlib.Concepts.PauliClifford.ExactRank.BooleanVec 1 :=
  fun x => fun _ => x ⟨0, by omega⟩

/-- The period of `simonTwoBitOracle`, in register coordinates. -/
def simonTwoBitPeriod : Qatlib.Foundations.PureStateMath.Reg 2 := fun j => j.val == 1

/-- The concrete promise instance: `simonTwoBitOracle` really is two-to-one
with period `simonTwoBitPeriod`, checked over all sixteen input pairs. -/
theorem simonTwoBitOracle_promise :
    Qatlib.Concepts.HspRecovery.ReductionCore.BooleanSimonPromise simonTwoBitOracle (Qatlib.Concepts.WalshMoment.Forrelation.regBooleanEquiv 2 simonTwoBitPeriod) := by
  simp only [Qatlib.Concepts.HspRecovery.ReductionCore.BooleanSimonPromise]
  decide

/-- The concrete promise instance, unfolded: `simonTwoBitOracle` really is
two-to-one with period `simonTwoBitPeriod`, checked over all sixteen input
pairs. -/
theorem simonTwoBitOracle_promise' (x y : Qatlib.Concepts.PauliClifford.ExactRank.BooleanVec 2) :
    simonTwoBitOracle x = simonTwoBitOracle y ↔
      x = y ∨ x = y + Qatlib.Concepts.WalshMoment.Forrelation.regBooleanEquiv 2 simonTwoBitPeriod := by
  simpa only [Qatlib.Concepts.HspRecovery.ReductionCore.BooleanSimonPromise] using
    (simonTwoBitOracle_promise x y)

/-- The concrete Gaussian record, in register coordinates: the zero label
followed by two copies of the label with the first bit set. -/
def simonTwoBitRecord : Fin 3 → Qatlib.Foundations.PureStateMath.Reg 2 :=
  fun i => match i.val with
    | 0 => fun _ => false
    | _ => fun j => j.val == 0

/-- The same record as a character transcript, the shape the actual fresh
Gaussian experiment produces. -/
def simonTwoBitCharacters : Fin 3 → AddChar (Qatlib.Concepts.PauliClifford.ExactRank.BooleanVec 2) ℂ :=
  fun i => Qatlib.Concepts.PauliClifford.ExactRank.booleanCharacterEquiv 2 (Qatlib.Concepts.WalshMoment.Forrelation.regBooleanEquiv 2 (simonTwoBitRecord i))

/-- The character transcript decodes to exactly the register record it was
built from. -/
theorem simonTwoBitRecord_eq :
    Qatlib.Concepts.HspRecovery.ReductionCore.simonRecordBits simonTwoBitCharacters = simonTwoBitRecord := by
  funext i
  have h : booleanDecodedSamples simonTwoBitCharacters i =
      Qatlib.Concepts.WalshMoment.Forrelation.regBooleanEquiv 2 (simonTwoBitRecord i) := by
    rw [booleanDecodedSamples_apply]
    exact Equiv.symm_apply_apply _ _
  simp only [Qatlib.Concepts.HspRecovery.ReductionCore.simonRecordBits, h, Equiv.symm_apply_apply]

/-! ## Phase A: the binary machine on the concrete record -/

/-- The actual decoder really decodes this record to the period. -/
example : Qatlib.Concepts.HspRecovery.ReductionCore.decodeSimonSecret simonTwoBitRecord = some simonTwoBitPeriod := by
  decide

/-- And it decodes the character transcript to the same period: the two
readings of one record agree. -/
example : Qatlib.Concepts.HspRecovery.ReductionCore.decodeSimonSecret (Qatlib.Concepts.HspRecovery.ReductionCore.simonRecordBits simonTwoBitCharacters) =
    some simonTwoBitPeriod := by
  rw [simonTwoBitRecord_eq]
  decide

/-- The verification output register of a candidate, in register coordinates. -/
def simonTwoBitOutput (t : Qatlib.Foundations.PureStateMath.Reg 2) : Qatlib.Foundations.PureStateMath.Reg 1 :=
  (Qatlib.Concepts.WalshMoment.Forrelation.regBooleanEquiv 1).symm (simonTwoBitOracle (Qatlib.Concepts.WalshMoment.Forrelation.regBooleanEquiv 2 t))

/-- The comparison machine accepts the decoded period: the two oracle values
agree, so the verification branch succeeds. -/
example : simonCompare (simonTwoBitOutput simonTwoBitPeriod)
    (simonTwoBitOutput (fun _ => false)) = true := by
  decide

/-- The comparison machine rejects a wrong candidate: the two oracle values
differ, so the verification branch fails. -/
example : simonCompare (simonTwoBitOutput (fun j => j.val == 0))
    (simonTwoBitOutput (fun _ => false)) = false := by
  decide

/-- The whole classical stage — tape read, binary comparison, decode — returns
exactly the verification output of the actual retry kernel on this record. -/
example : (match Qatlib.Concepts.HspRecovery.ReductionCore.decodeSimonSecret
      (fun i => fun j => simonSerializeBit simonTwoBitCharacters i j) with
    | none => none
    | some t => if simonCompare (simonTwoBitOutput t)
          (simonTwoBitOutput (fun _ => false)) then some t else none)
    = some simonTwoBitPeriod := by
  rw [simonDecodeMachine_agrees simonTwoBitCharacters, simonTwoBitRecord_eq]
  decide

/-- The failure branch of the same stage: on a record with no candidate the
classical stage returns no candidate either. -/
def simonNoCandidateRecord : Fin 3 → Qatlib.Foundations.PureStateMath.Reg 2 := fun _ => fun _ => false

example : Qatlib.Concepts.HspRecovery.ReductionCore.decodeSimonSecret simonNoCandidateRecord = none := by
  decide

/-- The degenerate branch: a record spanning the whole register space leaves
only the zero secret. -/
def simonFullRankRecord : Fin 3 → Qatlib.Foundations.PureStateMath.Reg 2 :=
  fun i => match i.val with
    | 0 => fun j => j.val == 0
    | 1 => fun j => j.val == 1
    | _ => fun j => j.val == 0 || j.val == 1

example : Qatlib.Concepts.HspRecovery.ReductionCore.decodeSimonSecret simonFullRankRecord = some (fun _ => false) := by
  decide

/-! ## Phase A: the declared resources on the same record -/

/-- The actual elimination's own bit-operation count on this record. -/
example : (Qatlib.Concepts.HspRecovery.ReductionCore.booleanEchelonRun (List.ofFn simonTwoBitRecord)).bitOps = 28 := by
  decide

/-- That count satisfies the displayed polynomial `bitOps` upper bound. -/
example : (Qatlib.Concepts.HspRecovery.ReductionCore.booleanEchelonRun (List.ofFn simonTwoBitRecord)).bitOps ≤
    simonBitOpsBound 2 := by
  decide

/-- The assigned ledger expression on this record is exactly
`2*Tf + (n+1)*n + m + 28`; this is not a fully implemented machine-cost claim. -/
example : simonClassicalBitLedger 1 4 simonTwoBitCharacters = 2*4 + 3*2 + 1 + 28 := by
  unfold simonClassicalBitLedger
  rw [simonTwoBitRecord_eq]
  rfl

/-- The declared ledger bound holds on this record. -/
example : simonClassicalBitLedger 1 4 simonTwoBitCharacters ≤
    2*4 + 3*2 + 1 + simonBitOpsBound 2 := by
  exact simonClassicalBitLedger_le 1 4 simonTwoBitCharacters

/-- The expected retry-count bound times this fixed record's assigned ledger,
at `Tf = 4`, `n = 2`, `m = 1`. No joint path-cost or classical oracle
bit-time realization is asserted by the type. -/
example : (generalUnboundedTime (simonVerifiedRetryKernel simonTwoBitOracle)
      (Sum.inr ()) : ℝ≥0∞) * (simonClassicalBitLedger 1 4 simonTwoBitCharacters : ℕ) ≤
    (2 : ℝ≥0∞) * (2*(4:ℕ) + ((2:ℕ)+1)*(2:ℕ) + (1:ℕ) + simonBitOpsBound 2) :=
  clause4_bit_time_bound simonTwoBitOracle simonTwoBitPeriod simonTwoBitOracle_promise 4
    simonTwoBitCharacters

/-! ## `SimonTwoSidedAmplification` on concrete oracles -/

/-- An injective one-bit oracle, for the false-reject side of the
amplification. -/
def simonInjectiveOracle : Qatlib.Concepts.PauliClifford.ExactRank.BooleanVec 1 → Qatlib.Concepts.PauliClifford.ExactRank.BooleanVec 1 := fun x => x

/-- The false-reject side: an injective oracle is essentially never rejected.
With `n = 1`, `k = 2` extra samples and `r = 2` runs, the block size is
`n + k = 3` and the per-run false-reject mass is `2^{-k}`. -/
example : (simonAmplifiedReject simonInjectiveOracle 3 2) true ≤
    ENNReal.ofReal ((2 : ℝ) * (1 / 2 : ℝ) ^ 2) := by
  exact (simonNegligibleErrorAmplification 1 (Qatlib.Concepts.PauliClifford.ExactRank.BooleanVec 1) simonInjectiveOracle 2 2
    (by omega)).1 (by
      intro a b hab
      simpa [simonInjectiveOracle] using hab)

/-- The near-period side of the concrete two-bit oracle: the promise makes the
near-period set empty, so the false-accept bound applies with a zero premise. -/
example : (simonAmplifiedReject simonTwoBitOracle 4 2) false ≤
    ENNReal.ofReal ((3 / 4 : ℝ) ^ 2) := by
  refine (simonNegligibleErrorAmplification 2 (Qatlib.Concepts.PauliClifford.ExactRank.BooleanVec 1) simonTwoBitOracle 2 2
    (by omega)).2.1 (Qatlib.Concepts.WalshMoment.Forrelation.regBooleanEquiv 2 simonTwoBitPeriod) ?_ ?_
  · decide
  · have hEq (x : Qatlib.Concepts.PauliClifford.ExactRank.BooleanVec 2) :
        simonTwoBitOracle (x + Qatlib.Concepts.WalshMoment.Forrelation.regBooleanEquiv 2 simonTwoBitPeriod) = simonTwoBitOracle x :=
      (simonTwoBitOracle_promise' (x + Qatlib.Concepts.WalshMoment.Forrelation.regBooleanEquiv 2 simonTwoBitPeriod) x).mpr (Or.inr rfl)
    have hset : {x : Qatlib.Concepts.PauliClifford.ExactRank.BooleanVec 2 |
        simonTwoBitOracle x ≠ simonTwoBitOracle (x + Qatlib.Concepts.WalshMoment.Forrelation.regBooleanEquiv 2 simonTwoBitPeriod)} = ∅ := by
      ext x
      simp [hEq]
    rw [hset]
    simp

/-- The fresh-experiment resource ledger of the same amplified decision. -/
example : (Qatlib.Concepts.HspRecovery.ReductionCore.simonDecodedRun simonTwoBitOracle 4).2.1 = 4 ∧
    (Qatlib.Concepts.HspRecovery.ReductionCore.simonDecodedRun simonTwoBitOracle 4).2.2.1 = 2 * 4 :=
  simonDecodedRun_ledger (k := 2) simonTwoBitOracle

/-- Each fresh run of the amplified decision has the law of one fresh decoded
run: the `r` runs really are `r` independent fresh blocks. -/
example : PMF.map (fun v => v (0 : Fin 2))
      (simonFreshRuns simonTwoBitOracle 4 2) = (Qatlib.Concepts.HspRecovery.ReductionCore.simonDecodedRun simonTwoBitOracle 4).1 :=
  simonFreshRuns_marginal simonTwoBitOracle 4 0

/-- The total resource of the two-run amplified decision on the concrete
oracle: two fresh blocks of four samples each, so `2·4` oracle queries,
`2·2·4` matrix-macro gates and `2·4` measurements. -/
example : 2 * (Qatlib.Concepts.HspRecovery.ReductionCore.simonDecodedRun simonTwoBitOracle 4).2.1 = 2 * (2 + 2) ∧
    2 * (Qatlib.Concepts.HspRecovery.ReductionCore.simonDecodedRun simonTwoBitOracle 4).2.2.1 = 2 * (2 * (2 + 2)) ∧
    2 * (Qatlib.Concepts.HspRecovery.ReductionCore.simonDecodedRun simonTwoBitOracle 4).2.2.2 = 2 * (2 + 2) := by
  obtain ⟨-, h2, h3, h4⟩ := simonAmplifiedTotalLedger (k := 2) (r := 2) simonTwoBitOracle
  exact ⟨h2, h3, h4⟩

/-- At the paper's schedule `k = 2n`, `r = n`, the amplified decision charges
`3n²` oracle queries, `6n²` matrix-macro gates and `3n²` measurements. -/
example : 2 * (Qatlib.Concepts.HspRecovery.ReductionCore.simonDecodedRun simonTwoBitOracle (2 + 2 * 2)).2.1 = 3 * 2 ^ 2 ∧
    2 * (Qatlib.Concepts.HspRecovery.ReductionCore.simonDecodedRun simonTwoBitOracle (2 + 2 * 2)).2.2.1 = 6 * 2 ^ 2 ∧
    2 * (Qatlib.Concepts.HspRecovery.ReductionCore.simonDecodedRun simonTwoBitOracle (2 + 2 * 2)).2.2.2 = 3 * 2 ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := simonAmplifiedPaperSchedule 2 (Qatlib.Concepts.PauliClifford.ExactRank.BooleanVec 1) simonTwoBitOracle
  exact ⟨h1, h2, h3⟩

/-- A concrete adaptive procedure that really queries the oracle once. -/
def simonOneQueryTree : SimonQueryTree 1 :=
  SimonQueryTree.ask (fun _ => 0) (fun _ => SimonQueryTree.halt false)

/-- The one-query procedure stays inside the `2^(n/4)` budget. -/
theorem simonOneQueryTree_bounded :
    SimonQueryTree.bounded (PMF.pure simonOneQueryTree) (2 ^ (1 / 4)) := by
  intro τ hτ
  have hne : (PMF.pure simonOneQueryTree τ) ≠ 0 := by
    intro hz
    have hz' : (PMF.pure simonOneQueryTree τ).toReal = 0 := by
      rw [hz, ENNReal.toReal_zero]
    linarith
  have hmem : τ ∈ (PMF.pure simonOneQueryTree).support :=
    (PMF.mem_support_iff _ _).mpr hne
  have hτ : τ = simonOneQueryTree := by simpa using hmem
  subst hτ
  have hsup : Finset.sup (Finset.univ : Finset (Qatlib.Concepts.PauliClifford.ExactRank.BooleanVec 1)) (fun _ => 0) = 0 := by
    apply le_antisymm
    · exact Finset.sup_le (fun b _ => Nat.zero_le _)
    · exact bot_le
  simp only [simonOneQueryTree, SimonQueryTree.maxQueries, hsup]
  omega

/-- Theorem 3.3's separation bound on that concrete procedure. -/
example : simonOracleGuessMass (PMF.pure simonOneQueryTree) ≤
    ENNReal.ofReal (1 / 2 + (2 : ℝ) ^ (-((1 : ℕ) : ℝ) / 2)) := by
  exact simonClassicalRandomOracleBound 1 (by omega) (PMF.pure simonOneQueryTree)
    simonOneQueryTree_bounded

end Tests.SimonNativeRetryConstruction

end

end QatlibTests.SimonMachineCompletionCoreRegression
