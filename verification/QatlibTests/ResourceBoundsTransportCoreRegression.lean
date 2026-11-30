/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
public import Qatlib.Foundations.PureStateMath.MixedState
public import Qatlib.Foundations.PureStateMath.Qubit
public import Qatlib.Foundations.QueryWordCore.Circuit
public import Qatlib.Concepts.ResourceBounds.AsymBounds.ResourceBoundsDefs
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.ResourceBoundsTransport
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.ResourceBoundsTransportFreshCopy
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.ResourceBoundsTransportGrowth
public import Qatlib.Concepts.ResourceBounds.AsymBounds.ResourceBoundsTransportImplBounds
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.ResourceBoundsTransportLiveWire
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.ResourceBoundsTransportObligations

@[expose] public section

open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.QueryWordCore.Circuit

namespace QatlibTests.ResourceBoundsTransportCoreRegression
open Qatlib.Concepts.AdaptiveCP.BranchTrace.CompletelyPositive
open Qatlib.Concepts.ResourceBounds.AsymBounds.WorkLedger
open Qatlib.Concepts.QspSimulation.Achievability.HasRealParity
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum.GateCompiler
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.ResourceBounds.AsymBounds
open Qatlib.Concepts.ResourceBounds.AsymBounds.ResourceBoundsDefs.Account
open Qatlib.Concepts.ResourceBounds.AsymBounds.FreshLedger
open Qatlib.Concepts.ResourceBounds.AsymBounds.FreshPeak
open Qatlib.Concepts.ResourceBounds.AsymBounds.PeakLedger
open Qatlib.Concepts.ResourceBounds.AsymBounds.ResourceBoundsDefs
open Qatlib.Concepts.ResourceBounds.AsymBounds.ResourceBoundsDefs.DynStep
open Qatlib.Concepts.StoppingCore.InterruptBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.AdversaryBounds.AdvDuality.ResourceBoundsTransportLiveWire
open Qatlib.Concepts.FreshCopyExec.QpeConsumers
open Qatlib.Concepts.LcuQsvtApprox.PhaseRecovery
open Qatlib.Concepts.QueryComplexity.AdversarySearch

/-!
# Foundations-RESOURCE-BOUNDS transport regression (strict consumer)

This is the strict regression consumer for the Dev-side transport layer of
`Foundations-RESOURCE-BOUNDS`.  It does not restate the mathematics: it *uses* the
constructed interfaces through their public FQNs, so that a regression in the
transport layer, in the five fresh-copy consumer adapters, or in the four
endpoint theorems is caught by the global closure check.

The checked consumers are:

* the unified account split into its sum-work and max-peak ledgers, with the
  sequential and parallel composition laws;
* the five fresh-copy consumer adapters, each with its own named position map
  and its same-execution bridge to the frozen fresh-copy interpreter;
* the peak-convention gap: the live peak transports, the workspace peak
  provably does not, and `FreshPeak` is the correct bridge;
* the four endpoint theorems `g1_complete` … `g4_complete`;
* the whole-goal endpoints `g1_spec_complete` … `g4_spec_complete`, which carry
  the frozen claim *and* the per-goal Dev-side transport obligations;
* the LCU dynamic-allocation check: the LCU gate count with a live-wire peak
  of one, never a static address ceiling;
* the repetition laws of the two conventions: the sum-work ledger scales with
  repetition, the max-peak ledger does not;
* the step profile verified against the actual execution, and the public
  `ResourceCost` bridge preserved by the split;
* the concrete mis-reporting of a uniform first-position reading of the
  fresh-copy quadruples;
* the full-ledger budget and the implementation relation of the migrated
  search consumer;
* the Ω side of the growth transport and the compiled-error Θ transport;
* the **input-size** growth axis: the real search consumer's query and gate
  ledgers are big-Θ of the square root of the search space over the
  input-size growth filter, read on a concrete instance and at the boundary
  of the axis;
* the reset / discard / uncompute / release live-wire semantics, including the
  witness that peak space is a live-wire maximum and not a count of
  allocations;
* the peak laws of the frozen fresh-copy cost record and the sharp witness
  that the fresh-register peak of a traversal is not its number of copies.
-/

set_option autoImplicit false

namespace ResourceBoundsTransportRegression

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality.ResourceBoundsTransportObligations
/-- The sum-work and max-peak ledgers of the unified account split exactly the
account, and the two conventions are not identified. -/
example (a b : Account) :
    workOf (Account.seq a b) = (workOf a).add (workOf b) ∧
      peakOf (Account.seq a b) = (peakOf a).takeMax (peakOf b) ∧
      workOf (Account.par a b) = (workOf a).add (workOf b) ∧
      peakOf (Account.par a b) = (peakOf a).add (peakOf b) := by
  exact ⟨Account.seq_work a b, Account.seq_peak a b, Account.par_work a b,
    Account.par_peak a b⟩

/-- The copy-driven consumer adapter: its quadruple reads
`(copies, partialSwaps, discards, bitQueries)`. -/
example (D M n : ℕ) (hM : 2 ≤ M) (hn : 0 < n) :
    copyDrivenLedger D M n = ⟨(M - 1) * n, (M - 1) * n, 0, (M - 1) * n, 0⟩ :=
  copyDrivenLedger_eq D M n hM hn

/-- The local fresh-copy consumer adapter: its quadruple reads
`(localGates, copies, discards, bitQueries)` — the first position is *not* a
copy count. -/
example (n M s : ℕ) (hM : 2 ≤ M) :
    localCopyLedger n M s =
      ⟨(M - 1) * s, 0, (M - 1) * s * (36 * n + 7), (M - 1) * s, 0⟩ :=
  localCopyLedger_eq n M s hM

/-- The numerical fresh-copy consumer adapter: its quadruple reads
`(localGates, copies, discards, bitQueries)`, exactly as the local consumer. -/
example (n M b : ℕ) (hM : 0 < M) :
    numericCopyLedger n M b =
      ⟨(M - 1) * 2 ^ b, 0, (M - 1) * 2 ^ b * (36 * n + 4), (M - 1) * 2 ^ b, 0⟩ :=
  numericCopyLedger_eq n M b hM

/-- The two-species consumer adapter: its quadruple reads
`(copies, partialSwaps, discards, bitQueries)` and counts both species. -/
example (D M n : ℕ) :
    twoSpeciesLedger D M n =
      ⟨2 * (M - 1) * n, 2 * (M - 1) * n, 0, 2 * (M - 1) * n, 0⟩ :=
  twoSpeciesLedger_eq D M n

/-- The plain fresh-copy composition consumer adapter: its quadruple reads
`(copies, partialSwapMacros, discards, bitQueries)`. -/
example (D : ℕ) (angles : List ℝ) :
    plainCompositionLedger D angles = ⟨angles.length, angles.length, 0, angles.length, 0⟩ :=
  plainCompositionLedger_eq D angles

/-- The same-execution bridges of the copy-driven and two-species consumers are
usable on the same circuit. -/
example {n M : ℕ} (ρ : Qatlib.Foundations.PureStateMath.Operator (2 ^ n)) (σ : Qatlib.Foundations.PureStateMath.Operator (2 ^ n))
    (C : Qatlib.Foundations.QueryWordCore.Circuit.Circuit (Qatlib.Concepts.FreshCopyExec.QpeConsumers.Register n M)) :
    copyQPEProgramResources n C =
      ((freshWordCost (Qatlib.Concepts.FreshCopyExec.QpeConsumers.compileDirect n M n ρ C)).copies,
       (freshWordCost (Qatlib.Concepts.FreshCopyExec.QpeConsumers.compileDirect n M n ρ C)).partialSwaps,
       (freshWordCost (Qatlib.Concepts.FreshCopyExec.QpeConsumers.compileDirect n M n ρ C)).discards,
       (freshWordCost (Qatlib.Concepts.FreshCopyExec.QpeConsumers.compileDirect n M n ρ C)).bitQueries) ∧
      copyQPEProgramResources (2 * n) C =
        ((freshWordCost (Qatlib.Concepts.FreshCopyExec.QpeConsumers.compileTwo n M n ρ σ C)).copies,
         (freshWordCost (Qatlib.Concepts.FreshCopyExec.QpeConsumers.compileTwo n M n ρ σ C)).partialSwaps,
         (freshWordCost (Qatlib.Concepts.FreshCopyExec.QpeConsumers.compileTwo n M n ρ σ C)).discards,
         (freshWordCost (Qatlib.Concepts.FreshCopyExec.QpeConsumers.compileTwo n M n ρ σ C)).bitQueries) := by
  exact ⟨copyDriven_same_execution ρ C, twoSpecies_same_execution ρ σ C⟩

/-- The same-execution bridges of the local, numerical and plain-composition
consumers are usable. -/
example {n M : ℕ} (s : ℕ) (ρ : Qatlib.Foundations.PureStateMath.Operator (2 ^ n))
    (C : Qatlib.Foundations.QueryWordCore.Circuit.Circuit (Qatlib.Concepts.FreshCopyExec.QpeConsumers.Register n M)) :
    (FreshLedger.local (localCopyQPEProgramResources n s C)).copies =
        (freshWordCost (Qatlib.Concepts.FreshCopyExec.QpeConsumers.compileLocal n M s ρ C)).copies ∧
      (FreshLedger.local (localCopyQPEProgramResources n s C)).discards =
        (freshWordCost (Qatlib.Concepts.FreshCopyExec.QpeConsumers.compileLocal n M s ρ C)).discards ∧
      (FreshLedger.local (localCopyQPEProgramResources n s C)).bitQueries =
        (freshWordCost (Qatlib.Concepts.FreshCopyExec.QpeConsumers.compileLocal n M s ρ C)).bitQueries :=
  localCopy_same_execution s ρ C

/-- The peak-convention gap is exactly as stated: the live peak transports, the
workspace peak does not, and the fresh-copy peak pair is the correct bridge. -/
example (a b : Qatlib.Concepts.FreshCopyExec.QpeConsumers.Cost) :
    (Account.ofFreshCost (Qatlib.Concepts.FreshCopyExec.QpeConsumers.seqCost a b)).livePeak =
        (Account.seq (Account.ofFreshCost a) (Account.ofFreshCost b)).livePeak ∧
      FreshPeak.ofCost (Qatlib.Concepts.FreshCopyExec.QpeConsumers.seqCost a b) =
        (FreshPeak.ofCost a).seq (FreshPeak.ofCost b) ∧
      ¬ (∀ x y : Qatlib.Concepts.FreshCopyExec.QpeConsumers.Cost,
          (Account.ofFreshCost (Qatlib.Concepts.FreshCopyExec.QpeConsumers.seqCost x y)).peakWorkspace =
            (Account.seq (Account.ofFreshCost x) (Account.ofFreshCost y)).peakWorkspace) := by
  exact ⟨ofFreshCost_livePeak_transported a b, freshPeak_transport a b,
    ofFreshCost_peakWorkspace_not_transported⟩

/-- The four endpoint theorems are available at the frozen claim types. -/
example : Clause1Claim ∧ Clause2Claim ∧ Clause3Claim ∧ Clause4Claim :=
  ⟨clause1_complete, clause2_complete, clause3_complete, clause4_complete⟩

/-- The migrated bound consumers are usable: the search upper bound and the
parity query lower bound. -/
example (n : ℕ) (W : Type) [Fintype W] [DecidableEq W] (w : W) (hn : 2 ≤ n) :
    Correct (singletonSearchTask n) (searchGen n W w) ∧
      QueryUpper (singletonSearchTask n) (fun _ => 2 ^ n) 1 :=
  search_upper_bound_consumer n W w hn

example (I W : Type) [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W] :
    QueryLower (parityGen : ParityProgram I W → Gen (I → Bool) ℝ) (parityTask I)
      (fun _ => Fintype.card I / 2) 1 :=
  parity_lower_bound_consumer I W

/-- The LCU/QSVT and random-stopping consumers are on the same-execution
ledger, and peak space is live-wire based. -/
example (n q : ℕ) :
    (lqAccount n q).basicGates =
        Qatlib.Concepts.LcuQsvtApprox.PhaseRecovery.lqSynthOpCount n + Qatlib.Concepts.LcuQsvtApprox.PhaseRecovery.lqJaTruncOpCount q ∧
      (lqAccount n q).queries = 0 ∧ (lqAccount n q).adjointQueries = 0 ∧
      (lqAccount n q).hamiltonianCount = 0 ∧ (lqAccount n q).livePeak = 0 :=
  lqAccount_ledgers n q

example (prep trial : ℕ) :
    (stoppingAccount prep trial).classicalBits = prep + trial ∧
      (Account.seq (stoppingAccount 2 3) (stoppingAccount 2 3)).classicalBits = 10 ∧
      weightedExpectedCost alternatingRetryKernel alternatingRetryCost (.inr false) = 10 :=
  stopping_consumer_same_execution prep trial

/-- The LCU dynamic-allocation check: the frozen LCU gate count with a
live-wire peak of one, never the static address ceiling. -/
example (n : ℕ) :
    (account 0 (lcuDynamicWord n)).basicGates = Qatlib.Concepts.LcuQsvtApprox.PhaseRecovery.lqSynthOpCount n ∧
      (account 0 (lcuDynamicWord n)).livePeak = 1 ∧
      (account 0 (lcuDynamicWord n)).peakWorkspace = 1 := by
  exact lcu_dynamic_word n

/-- The repetition laws of the two conventions: the sum-work ledger scales
with repetition, the max-peak ledger does not, and the unified query count is
the uniform count of the block times the number of repetitions. -/
example (a : Account) (k : ℕ) :
    workOf (Account.repeat a k) = (workOf a).smul k ∧
      peakOf (Account.repeat a (Nat.succ k)) = peakOf a ∧
      queryCountOf (Account.repeat a k) = k * queryCountOf a :=
  ⟨workOf_repeat a k, peakOf_repeat_succ a k, queryCountOf_repeat a k⟩

/-- The step profile is verified by the actual execution of that step. -/
example (base : ℕ) (s : DynStep) :
    (profileOf s).basicGates = (account base [s]).basicGates ∧
      (profileOf s).classicalBits = (account base [s]).classicalBits :=
  profileOf_execution_verified base s

/-- The public `ResourceCost` compatibility bridge survives the split: the
work ledger carries the work fields, the peak ledger carries the peak field. -/
example (a : Account) :
    (workOf a).queries + (workOf a).adjointQueries = a.toResourceCost.queries ∧
      (workOf a).macroGates = a.toResourceCost.macroGates ∧
      (workOf a).basicGates = a.toResourceCost.basicGates ∧
      (workOf a).depth = a.toResourceCost.depth ∧
      (workOf a).classicalBits = a.toResourceCost.classicalBits ∧
      (peakOf a).livePeak = a.toResourceCost.peakSpace := by
  obtain ⟨h1, h2, h3, h4, h5, _, h7⟩ := split_preserves_public_cost a
  exact ⟨h1, h2, h3, h4, h5, h7⟩

/-- The unified query count of a fresh-copy consumer is its original
bit-query count. -/
example (l : FreshLedger) (fm pf pc : ℕ) :
    queryCountOf (l.account fm pf pc) = l.bitQueries :=
  freshLedger_unified_query_count l fm pf pc

/-- A uniform reading of the first position of every fresh-copy quadruple
mis-reports the local consumer: its first position is the local-gate count,
which over-reports the copies by the factor `36 * n + 7`. -/
example (n M s : ℕ) (hM : 2 ≤ M) (hs : 0 < s) :
    (localCopyLedger n M s).localGates = (localCopyLedger n M s).copies * (36 * n + 7) ∧
      (localCopyLedger n M s).localGates > (localCopyLedger n M s).copies :=
  uniform_reading_misreports_local n M s hM hs

/-- The same mis-reporting for the numerical consumer, with the factor
`36 * n + 4`. -/
example (n M b : ℕ) (hM : 2 ≤ M) :
    (numericCopyLedger n M b).localGates = (numericCopyLedger n M b).copies * (36 * n + 4) ∧
      (numericCopyLedger n M b).localGates > (numericCopyLedger n M b).copies :=
  uniform_reading_misreports_numeric n M b hM

/-- The migrated search consumer satisfies the implementation relation with a
full-ledger budget: output, success event and resource ledger all come from
one and the same execution. -/
example (n : ℕ) (W : Type) [Fintype W] [DecidableEq W] (w : W) (hn : 2 ≤ n) :
    Implements (singletonSearchTask n) (searchGen n W w) (searchBudget n W) :=
  search_implements_budget n W w hn

/-- The Ω side of the growth transport: big-Ω is reflexive and transitive, and
a compiled budget bounded from below by the polylogarithmic factor is a
big-Ω of that factor with the lower constant fixed before the instance. -/
example {α : Type*} (F : Filter α) (f : α → ℝ) : BigOmega F f f :=
  bigOmega_refl F f

example {α : Type*} (F : Filter α) (f g h : α → ℝ)
    (hfg : BigOmega F f g) (hgh : BigOmega F g h) : BigOmega F f h :=
  bigOmega_trans F f g h hfg hgh

example (k c : ℕ) (n : ℕ) (wordLen : GateBudget) (hc : 1 ≤ c)
    (hcert : ∀ E : ℝ, 1 ≤ E → ∃ s : SynthCertificate n,
      c * polylog k E ≤ wordLen n E ∧ Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordLegal n s.word = true) :
    BigOmega precFilter (fun E => wordLen n E) (polylog k) :=
  gate_budget_bigOmega k c n wordLen hc hcert

/-- The lower-side premises share the upper-side cost unit. -/
example (repr work aux : ℕ) (p : LowerPremises)
    (h : p.reprBits = repr ∧ p.workTape = work ∧ p.auxBits = aux) :
    lowerCost p = repr + work + aux :=
  lower_premises_same_cost_unit repr work aux p h

/-- A discarded wire still charges its peak, and the run is charged for the
discard itself. -/
example :
    (account 0 [DynStep.alloc 0, DynStep.releaseDirty 0]).livePeak = 1 ∧
      (account 0 [DynStep.alloc 0, DynStep.releaseDirty 0]).peakWorkspace = 1 ∧
      (account 0 [DynStep.alloc 0, DynStep.releaseDirty 0]).classicalBits = 5 ∧
      (account 0 [DynStep.alloc 0, DynStep.releaseDirty 0]).depth = 2 ∧
      finalLive 0 [DynStep.alloc 0, DynStep.releaseDirty 0] = [] :=
  discard_charges_peak

/-- A reset keeps the wire live: the program is balanced only after an
explicit release. -/
example :
    finalLive 0 [DynStep.alloc 0, DynStep.reset 0] = [0] ∧
      ¬ balanced 0 [DynStep.alloc 0, DynStep.reset 0] ∧
      balanced 0 [DynStep.alloc 0, DynStep.reset 0, DynStep.releaseClean 0] :=
  reset_keeps_wire_live

/-- The interpreter-extracted classical-bit charges of the allocation and
release family. -/
example (w : ℕ) :
    (DynStep.alloc w).stepAccount.classicalBits = 1 ∧
    (DynStep.releaseClean w).stepAccount.classicalBits = 2 ∧
    (DynStep.releaseDirty w).stepAccount.classicalBits = 4 ∧
    (DynStep.reset w).stepAccount.classicalBits = 3 ∧
    (DynStep.uncompute w).stepAccount.classicalBits = 3 :=
  dynStep_release_bitCharges w

/-- Peak space is a live-wire maximum, not a count of allocations: three
allocation/release cycles still have a live peak of one wire, while the
sum-work ledgers charge all three cycles. -/
example :
    (account 0 (repeatWord [DynStep.alloc 0, DynStep.releaseClean 0] 3)).livePeak = 1 ∧
      (account 0 (repeatWord [DynStep.alloc 0, DynStep.releaseClean 0] 3)).peakWorkspace = 1 ∧
      (account 0 (repeatWord [DynStep.alloc 0, DynStep.releaseClean 0] 3)).classicalBits = 9 ∧
      (account 0 (repeatWord [DynStep.alloc 0, DynStep.releaseClean 0] 3)).depth = 6 :=
  peak_not_allocation_count

/-- The peak laws of the frozen fresh-copy cost record: the two peak ledgers
combine by componentwise maximum, and repetition does not raise them. -/
example (a b : Qatlib.Concepts.FreshCopyExec.QpeConsumers.Cost) :
    (Qatlib.Concepts.FreshCopyExec.QpeConsumers.seqCost a b).peakFreshRegisters =
        max a.peakFreshRegisters b.peakFreshRegisters ∧
      (Qatlib.Concepts.FreshCopyExec.QpeConsumers.seqCost a b).peakCleanQubits =
        max a.peakCleanQubits b.peakCleanQubits :=
  ⟨seqCost_peakFreshRegisters a b, seqCost_peakCleanQubits a b⟩

example (c : Qatlib.Concepts.FreshCopyExec.QpeConsumers.Cost) (k : ℕ) :
    (repCost c (k + 1)).peakFreshRegisters = c.peakFreshRegisters ∧
      (repCost c (k + 1)).peakCleanQubits = c.peakCleanQubits :=
  repCost_peak_succ c k

/-- The fresh-copy peak is not the number of copies: the same traversal that
appends `s` fresh copies has a fresh-register peak of one. -/
example (n M : ℕ) (ρ : Qatlib.Foundations.PureStateMath.Operator (2 ^ n)) (θ : ℝ) (s : ℕ) (hs : 1 < s) :
    (repCost (Qatlib.Concepts.FreshCopyExec.QpeConsumers.stepCost (@Qatlib.Concepts.FreshCopyExec.QpeConsumers.Op.direct n M ρ θ)) s).copies = s ∧
      (repCost (Qatlib.Concepts.FreshCopyExec.QpeConsumers.stepCost (@Qatlib.Concepts.FreshCopyExec.QpeConsumers.Op.direct n M ρ θ)) s).peakFreshRegisters = 1 ∧
      (repCost (Qatlib.Concepts.FreshCopyExec.QpeConsumers.stepCost (@Qatlib.Concepts.FreshCopyExec.QpeConsumers.Op.direct n M ρ θ)) s).copies
        ≠ (repCost (Qatlib.Concepts.FreshCopyExec.QpeConsumers.stepCost (@Qatlib.Concepts.FreshCopyExec.QpeConsumers.Op.direct n M ρ θ)) s).peakFreshRegisters :=
  fresh_copy_peak_not_copy_count n M ρ θ s hs

/-- The same run reads the copy count as a sum (three steps of depth per
repetition) and the fresh-register peak as a maximum (one live register). -/
example (n M : ℕ) (ρ : Qatlib.Foundations.PureStateMath.Operator (2 ^ n)) (θ : ℝ) (s : ℕ) :
    (Account.ofFreshCost (repCost
        (Qatlib.Concepts.FreshCopyExec.QpeConsumers.stepCost (@Qatlib.Concepts.FreshCopyExec.QpeConsumers.Op.direct n M ρ θ)) s)).depth = 3 * s ∧
      (Account.ofFreshCost (repCost
        (Qatlib.Concepts.FreshCopyExec.QpeConsumers.stepCost (@Qatlib.Concepts.FreshCopyExec.QpeConsumers.Op.direct n M ρ θ)) s)).livePeak
          = if 0 < s then 1 else 0 :=
  fresh_copy_account_sum_and_max n M ρ θ s

/-- **The input-size growth axis, on a concrete instance of the real search
program.**  At input size six the search space is `2⁶ = 64` and its square root
is eight; the account of the actual workspace Grover program carries exactly
the iteration count and `3k + 3` macro gates, the iteration budget is at least
a quarter of the square root, and the search angle obeys the chord bound. -/
example :
    searchSpace 6 = 64 ∧ searchSizeCost 6 = 8 ∧
      (searchAccount 6).queries = singletonSearchIterations 6 ∧
      (searchAccount 6).macroGates = 3 * singletonSearchIterations 6 + 3 ∧
      (singletonSearchIterations 6 : ℝ) ≥ 2 ∧
      singletonSearchAngle 6 ≤ Real.pi / 16 := by
  have hsqrt64 : Real.sqrt (64 : ℝ) = 8 := by
    have h := Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)
    have h8 : (8 : ℝ) ^ 2 = 64 := by norm_num
    rw [h8] at h
    exact h
  refine ⟨?_, ?_, search_account_queries 6, search_account_gates 6, ?_, ?_⟩
  · norm_num [searchSpace]
  · rw [show searchSizeCost 6 = Real.sqrt (64 : ℝ) by norm_num [searchSizeCost, searchSpace]]
    exact hsqrt64
  · have h := search_iterations_lower 6 (by omega)
    rw [show searchSpace 6 = (64 : ℝ) by norm_num [searchSpace]] at h
    rw [hsqrt64] at h
    linarith
  · have h := search_angle_bound 6 (by omega)
    rw [show searchSpace 6 = (64 : ℝ) by norm_num [searchSpace]] at h
    rw [hsqrt64] at h
    linarith

/-- **The input-size Θ transport of the real search program.**  The query ledger
and the gate ledger of the actual workspace Grover program are big-Θ of the
square root of the search space over the input-size growth filter, in the same
cost units and the same growth vocabulary. -/
example :
    BigO sizeFilter (fun n => (searchAccount n).queries) searchSizeCost ∧
      BigOmega sizeFilter (fun n => (searchAccount n).queries) searchSizeCost ∧
      BigTheta sizeFilter (fun n => (searchAccount n).queries) searchSizeCost ∧
      BigTheta sizeFilter (fun n => (searchAccount n).macroGates) searchSizeCost :=
  ⟨search_query_bigO_size, search_query_bigOmega_size, search_query_bigTheta_size,
    search_gates_bigTheta_size⟩

/-- **The boundary of the input-size axis.**  The Ω side is claimed from input
size four upwards — the smallest size at which the square root of the search
space already reaches four — and the O side from input size two upwards, the
smallest size at which the frozen search bound holds. -/
example : (singletonSearchIterations 4 : ℝ) ≥ Real.sqrt (searchSpace 4) / 4 :=
  search_iterations_lower 4 (by omega)

example (n : ℕ) (hn : 2 ≤ n) :
    (singletonSearchIterations n : ℝ) ≤ Real.pi * Real.sqrt (searchSpace n) / 4 := by
  obtain ⟨_, _, _, _, hkk, _⟩ := workspace_singleton_angle_and_rounding n hn
  have hcard : (Fintype.card (Qatlib.Foundations.PureStateMath.Reg n) : ℝ) = searchSpace n := by
    rw [Qatlib.Foundations.PureStateMath.card_reg]; simp [searchSpace]
  rw [hcard] at hkk
  exact hkk

/-- **The input-size growth axis is discharged as a whole.** -/
example : Clause3SizeAxis := clause3_size_axis_complete

/-- **The four whole-goal endpoints.**  Each carries the frozen claim *and* the
Dev-side transport obligations that the frozen claim does not state, so that
the complete original obligation of every goal is one checkable statement. -/
example :
    Clause1Claim ∧ Clause1TransportSpec ∧ Clause2Claim ∧ Clause2TransportSpec ∧
      Clause3Claim ∧ Clause3TransportSpec ∧ Clause4Claim ∧ Clause4TransportSpec :=
  ⟨clause1_complete, clause1_transport_complete, clause2_complete, clause2_transport_complete,
    clause3_complete, clause3_transport_complete, clause4_complete, clause4_transport_complete⟩

/-- The whole-goal endpoints themselves: each is the frozen claim conjoined with
the Dev-side transport obligations of that goal. -/
example : Clause1Claim ∧ Clause1TransportSpec := clause1_spec_complete

example : Clause2Claim ∧ Clause2TransportSpec := clause2_spec_complete

example : Clause3Claim ∧ Clause3TransportSpec := clause3_spec_complete

example : Clause4Claim ∧ Clause4TransportSpec := clause4_spec_complete

end ResourceBoundsTransportRegression

end QatlibTests.ResourceBoundsTransportCoreRegression
