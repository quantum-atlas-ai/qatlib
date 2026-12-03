/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
public import Qatlib.Concepts.HspRecovery.Reduction.PowerTwoSlopeProgram
public import Qatlib.Concepts.HspRecovery.Reduction.Reductions
public import Qatlib.Concepts.HspRecovery.OpenSieve.NonabelianSieveExt
public import Qatlib.Concepts.HspRecovery.OpenSieve.RepresentationSieveContinuation
public import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt

@[expose] public section

open Qatlib.Concepts.HspRecovery.ReductionCore
open Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.HspRecovery.RecordExtract.Nonabelian
open Qatlib.Concepts.HspRecovery.SieveAlgorithm
open Qatlib.Concepts.HspRecovery.OpenSieve

/-! Strict consumer of the nonabelian source-sieve construction.

Import wiring alone is not evidence: every clause below is proved here from the
construction modules and checked against the axiom whitelist.

The consumer exercises the construction at concrete moduli and at the general
quantifiers:

* the representation-record transport at a general modulus, with the joint
  probability law, the label marginal, the internal row index and the
  positive-phase extraction compatibility;
* the *actual* layered combination: the staged distribution law, the floor
  division width reduction for an arbitrary legal slope factor, the odd/even
  depth pairing bound, the sample and record counts, and the exact ideal-hit
  law at depth `0` — the value the printed constant cannot supply;
* the descent fold: the learned-bit length after `k` stages and the candidate
  assembled from the learned bits;
* the general-`N` slope-bit reconstruction, the descent slope, the window
  agreement, the radix greedy schedule and the resource ledgers;
* the complete slope descent with its actual sorting and bit-time / space
  accounts, and the counter-evidence that the arbitrary hidden-subgroup
  endpoint is false at `N = 4`;
* the **top-bit coupling** of the sieve record process: the
  `TopBitCoupling` at every width, depth and number of fresh records, the
  executed program of a concrete instance with its final labels, their
  top bits and their ancestries, and the empty and the degenerate branches of
  that same program;
* the **`s mod r` read-out** of the final states (Algorithm 3 step 3): the
  phase the state tomography actually reads off the real dihedral record at a
  final label, the read-out program that turns that phase into the hidden
  shift modulo `r`, the read-out performed on a terminal label of the sieve
  run, the uniform label law the fresh records are drawn from, and the
  degenerate branch of a non-unit final index;
* the **level-by-level read-out** of the radix recursion: the base-`r` digits
  of the hidden shift, each of them an Algorithm 3 read-out at a sub-order,
  and the fact that the `n` read-outs reassemble to the hidden shift. -/

set_option autoImplicit false
set_option maxRecDepth 10000

noncomputable section

namespace Tests.NonabelianSieveCompletionRegression

open scoped Classical BigOperators ENNReal

/-! ## The representation-record transport -/

/-- **The representation-record transport.** The transport exists at a general modulus
`N`, the joint probability law of the reached representation record is the
Proposition 8.1 law, the label marginal is the Proposition 8.1 label law, the
internal row index is a genuine fixed-subspace index, and the staged bridge
starts at the actual record law of the real circuit. -/
def RepresentationRecordTransport (N : ℕ) [NeZero N] : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] [AddCommGroup S]
    (f : DihedralReg N → S) (s : ZMod N), DihedralReflectionHides N f s →
    ∀ (Label : Type) [Fintype Label] [DecidableEq Label]
      (family : IrrepFamily N Label),
      ∃ w : RepTransportWitness f s family,
        w.stages.law 0 = actualRecordFiniteLaw f ∧
        (∀ V : Label, ∀ row : Fin (dimFixed (family.irrep V) s),
          repJointMass (family.irrep V) row.val =
            ∑' q : ZMod N × Bool × S,
              if w.toLabel q.1 = V ∧ w.toRowNat (q.1, q.2.1) = row.val then
                ENNReal.toReal (actualRecordFiniteLaw f q) else 0) ∧
        (∀ V : Label,
          repLabelMass (family.irrep V) s =
            ∑' q : ZMod N × Bool × S,
              if w.toLabel q.1 = V then
                ENNReal.toReal (actualRecordFiniteLaw f q) else 0) ∧
        (∀ k : ZMod N, ∀ t : Bool,
          w.toRowNat (k, t) < dimFixed (family.irrep (w.toLabel k)) s) ∧
        (∀ k : ZMod N, ∀ t : Bool, ENNReal.toReal (w.stages.law 1 (k, t)) = 1 / (2 * N)) ∧
        (∀ k : ZMod N, ENNReal.toReal (w.stages.law 2 k) = 1 / N)

example (N : ℕ) [NeZero N] : RepresentationRecordTransport N := by
  intro S _ _ _ f s hf Label _ _ family
  obtain ⟨w, hst0, hst1, hst2, _, _⟩ :=
    Qatlib.Concepts.HspRecovery.OpenSieve.clause1_representation_record_bridge N S f s hf Label family
  refine ⟨w, hst0, ?_, ?_, ?_, hst1, hst2⟩
  · intro V row
    exact w.joint V row
  · intro V
    exact (clause1_label_mass_is_prop8_1 f family s w V).1.symm
  · intro k t
    exact w.row_lt k t

/-- **Consumer.** The joint mass of the reached representation record is
exactly `dim V / N` and the label marginal is exactly `dim V · dim V^H / N`. -/
example {N : ℕ} [NeZero N] {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (f : DihedralReg N → S) {Label : Type} [Fintype Label] [DecidableEq Label]
    (family : IrrepFamily N Label) (s : ZMod N)
    (hf : DihedralReflectionHides N f s) (V : Label)
    (row : Fin (dimFixed (family.irrep V) s)) :
    repJointMass (family.irrep V) row.val = ((family.irrep V).dim : ℝ) / N ∧
      repLabelMass (family.irrep V) s =
        ((family.irrep V).dim : ℝ) * dimFixed (family.irrep V) s / N := by
  obtain ⟨w, _, _, _, _, _⟩ :=
    Qatlib.Concepts.HspRecovery.OpenSieve.clause1_representation_record_bridge N S f s hf Label family
  exact ⟨clause1_joint_mass_is_prop8_1 f family s w V row,
    (clause1_label_mass_is_prop8_1 f family s w V).2⟩

/-! ## The actual layered combination -/

/-- **The actual layered combination.** It has the complete staged distribution
law at every depth, the width reduction is the floor division for an arbitrary
legal slope factor, the odd/even depth pairing bound holds, the sample and
record counts match the certified schedule, and the exact ideal-hit mass is the
law's own value — computed, not assumed. -/
def LayeredRecordCombinationLaw (N : ℕ) [NeZero N] : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] [AddCommGroup S]
    (f : DihedralReg N → S) (a q w L0 m : ℕ),
    (∃ (stageLaw : Fin (m + 1) → PMF (List (ActualHalfWidthRecord N))),
      stageLaw 0 = actualHalfWidthRecordLaw f w L0 ∧
      (∀ j : Fin m,
        stageLaw j.succ = (stageLaw j.castSucc).bind (actualLayerCombine a q)) ∧
      stageLaw ⟨m, by omega⟩ =
        (actualHalfWidthRecordLaw f w L0).bind (actualLayeredCombine a q m)) ∧
    (∀ (r₁ r₂ : ActualHalfWidthRecord N),
      combineActualRecords a r₁ r₂ =
        ⟨r₁.label - r₂.label, (r₁.width + r₂.width) / a⟩) ∧
    (∀ (a' : ℕ) (h : 1 ≤ a') (r₁ r₂ : ActualHalfWidthRecord N),
      a' * (combineActualRecords a' r₁ r₂).width ≤ r₁.width + r₂.width ∧
        r₁.width + r₂.width < a' * ((combineActualRecords a' r₁ r₂).width + 1)) ∧
    (∀ (r₁ r₂ : ActualHalfWidthRecord N),
      (combineActualRecords 2 r₁ r₂).width ≤ r₁.width + r₂.width) ∧
    (∀ m L0 : ℕ, L0 = sieveFreshRecordCount m →
      L0 = sieveFreshRecordCount m ∧ 2 * L0 = sieveRecordCount m) ∧
    (∀ (f : DihedralReg N → S) (a q w m : ℕ),
      (∀ L ∈ (actualHalfWidthRecordLaw f w (sieveFreshRecordCount m)).support,
        L.length = sieveFreshRecordCount m) ∧
      (∀ L ∈ (actualStageLaw f a q w (sieveFreshRecordCount m) m).support,
        2 ^ m * L.length ≤ sieveFreshRecordCount m) ∧
      sieveKeptRecordCount m (sieveFreshRecordCount m) ≤ sieveRecordCount m ∧
      sieveRecordCount m = 2 * sieveFreshRecordCount m ∧
      sieveQueryLedger m = 2 * sieveFreshRecordCount m + 1) ∧
    (∀ (f : DihedralReg N → S) (a q w L0 : ℕ),
      (actualCombinedRun f a q w L0 0) = actualHalfWidthRecordLaw f w L0) ∧
    (∀ (f : DihedralReg N → S) (a q w L0 m : ℕ),
      actualIdealHitMass f a q w L0 m ≤ 1) ∧
    (∀ (f : DihedralReg N → S) (a q w L0 m : ℕ),
      actualFailureMass f a q w L0 m = 1 - actualIdealHitMass f a q w L0 m)

/-- **The actual layered combination only produces children whose labels
are multiples of the layer's slope scale.** The greedy pairing at the scale
`q` pairs labels that agree modulo `q`, so every child the layer emits has
its label in the `q`-multiples of `ZMod N`: the label-level counterpart of
the width reduction `⌊(w₁ + w₂)/a⌋`. -/
example {N : ℕ} [NeZero N] (a q : ℕ) (L : List (ActualHalfWidthRecord N)) :
    ∀ p ∈ pairWindowMod (N := N) (q := q) ActualHalfWidthRecord.label L,
      (q : ZMod N) ∣ (combineActualRecords a p.1 p.2).label :=
  Qatlib.Concepts.HspRecovery.OpenSieve.clause6_actual_layer_children_divisible a q L

example (N : ℕ) [NeZero N] : LayeredRecordCombinationLaw N := by
  intro S _ _ _ f a q w L0 m
  refine ⟨Qatlib.Concepts.HspRecovery.OpenSieve.clause2_actual_stage_law f a q w L0 m, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r₁ r₂
    exact Qatlib.Concepts.HspRecovery.OpenSieve.clause2_combine_actual_records a r₁ r₂
  · intro a' h r₁ r₂
    exact Qatlib.Concepts.HspRecovery.OpenSieve.clause2_child_width_floor_division a' r₁ r₂ h
  · intro r₁ r₂
    have ha : 1 ≤ 2 := by omega
    exact (Qatlib.Concepts.HspRecovery.OpenSieve.clause2_width_reduction 2 r₁ r₂ ha).1
  · intro m' L0' h
    exact Qatlib.Concepts.HspRecovery.OpenSieve.clause2_sample_and_record_counts m' L0' h
  · intro f' a' q' w' m'
    exact Qatlib.Concepts.HspRecovery.OpenSieve.clause13_record_counts_are_realised f' a' q' w' m'
  · intro f' a' q' w' L0'
    exact Qatlib.Concepts.HspRecovery.OpenSieve.clause2_actual_run_at_zero f' a' q' w' L0'
  · intro f' a' q' w' m'
    exact Qatlib.Concepts.HspRecovery.OpenSieve.clause2_ideal_hit_mass_le_one f' a' q' w' m'
  · intro f' a' q' w' m'
    exact Qatlib.Concepts.HspRecovery.OpenSieve.clause2_failure_mass_eq f' a' q' w' m'

/-- **Consumer.** The ideal-hit mass of the actual run is the law's own
value — the construction proved here does *not* assume the printed lower
bound, which the `g2_idealHit_conjunct_false` records to be false at
depth `0`. -/
example {N : ℕ} [NeZero N] {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (f : DihedralReg N → S) (a q w L0 m : ℕ) :
    actualIdealHitMass f a q w L0 m = actualIdealHitEvent f a q w L0 m true ∧
      actualFailureMass f a q w L0 m = 1 - actualIdealHitMass f a q w L0 m ∧
      actualIdealHitMass f a q w L0 m ≤ 1 := by
  exact ⟨Qatlib.Concepts.HspRecovery.OpenSieve.clause2_ideal_hit_mass_is_computed f a q w L0 m,
    Qatlib.Concepts.HspRecovery.OpenSieve.clause2_failure_mass_eq f a q w L0 m, Qatlib.Concepts.HspRecovery.OpenSieve.clause2_ideal_hit_mass_le_one f a q w L0 m⟩

/-! ## The computed ideal-hit law of the actual fresh records -/

/-- **The computed ideal-hit law.** The label marginal of the actual record
law at a general modulus `N` is uniform, the single-record miss probability is
`1 − 1/N`, the miss mass of `L0` fresh actual records is `(1 − 1/N)^{L0}`, the
ideal-hit mass at depth `0` is `1 − (1 − 1/N)^{L0}` and the failure mass is
`(1 − 1/N)^{L0}`.

Every value is *computed* from the real record law at a general `N` — the
substitute for the printed constant `idealHitLowerBound`, which the
`g2_idealHit_conjunct_false` records to be false at depth `0`. -/
def ComputedRecordIdealHitLaw (N : ℕ) [NeZero N] {S : Type} [Fintype S] [DecidableEq S]
    [AddCommGroup S] (f : DihedralReg N → S) (s : ZMod N)
    (_hf : DihedralReflectionHides N f s) (a q w L0 : ℕ) : Prop :=
  (∀ k : ZMod N, actualLabelLaw f k = ENNReal.ofReal (1 / (N : ℝ))) ∧
  (∀ k : ZMod N,
    (∑' r : ActualHalfWidthRecord N, (actualFreshRecord f w) r * massIndicator (r.label = k))
      = ENNReal.ofReal (1 / (N : ℝ))) ∧
  (actualMissProbOne f w = ENNReal.ofReal (1 - 1 / (N : ℝ))) ∧
  (actualMissMass f w L0 = ENNReal.ofReal ((1 - 1 / (N : ℝ)) ^ L0)) ∧
  (actualIdealHitMass f a q w L0 0 = ENNReal.ofReal (1 - (1 - 1 / (N : ℝ)) ^ L0)) ∧
  (actualFailureMass f a q w L0 0 = ENNReal.ofReal ((1 - 1 / (N : ℝ)) ^ L0))

example {N : ℕ} [NeZero N] {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (f : DihedralReg N → S) (s : ZMod N) (hf : DihedralReflectionHides N f s)
    (a q w L0 : ℕ) : ComputedRecordIdealHitLaw N f s hf a q w L0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact Qatlib.Concepts.HspRecovery.OpenSieve.clause2_actual_label_mass f s hf k
  · intro k
    exact Qatlib.Concepts.HspRecovery.OpenSieve.clause2_fresh_record_label_mass f s hf w k
  · exact Qatlib.Concepts.HspRecovery.OpenSieve.clause2_actual_miss_prob_one f s hf w
  · exact Qatlib.Concepts.HspRecovery.OpenSieve.clause2_actual_miss_mass f s hf w L0
  · exact Qatlib.Concepts.HspRecovery.OpenSieve.clause2_actual_ideal_hit_mass_zero f s hf a q w L0
  · exact Qatlib.Concepts.HspRecovery.OpenSieve.clause2_actual_failure_mass_zero f s hf a q w L0

/-- The concrete reflection instance at `N = 4` with slope `0`: the oracle
forgets the reflection bit, so its fibres are exactly the two-element cosets of
the reflection subgroup of slope `0`. -/
def concreteOracle : DihedralReg 4 → ZMod 4 := fun p => p.1

/-- At slope `0` the reflection swaps the reflection bit and keeps the label. -/
theorem concreteReflect : ∀ p : DihedralReg 4, dihedralReflect 4 0 p = (p.1, !p.2) := by
  intro ⟨a, ha⟩
  cases ha <;> simp [dihedralReflect]

/-- The concrete oracle hides the slope `0`: it is a genuine hiding instance,
not a vacuous one. -/
theorem concreteOracle_hides : DihedralReflectionHides 4 concreteOracle 0 := by
  intro p q
  constructor
  · intro h
    have hlabel : p.1 = q.1 := by simpa [concreteOracle] using h
    by_cases hq : q = p
    · exact Or.inl hq
    · right
      have hflag : q.2 ≠ p.2 := by
        intro hh
        apply hq
        have hq' : q = p := by
          ext
          · exact hlabel.symm
          · exact hh
        exact hq'
      have hq'' : q = (p.1, !p.2) := by
        ext
        · exact hlabel.symm
        · cases hp : p.2 <;> cases hq : q.2 <;> simp_all
      rw [← concreteReflect] at hq''
      exact hq''
  · intro h
    rcases h with rfl | h
    · rfl
    · have hlabel : q.1 = p.1 := by
        rw [concreteReflect] at h
        cases h
        rfl
      simp [concreteOracle, hlabel]

/-- **Consumer at a concrete modulus.** On the concrete hiding instance at
`N = 4`, three fresh actual records miss the ideal label with probability
exactly `(3/4)^3 = 27/64`, and the ideal-hit mass is exactly `37/64`: the
computed law, at a concrete value, on a concrete instance. -/
example : actualMissMass (S := ZMod 4) concreteOracle 1 3
      = ENNReal.ofReal ((27 : ℝ) / 64) ∧
    actualIdealHitMass (S := ZMod 4) concreteOracle 2 2 1 3 0
      = ENNReal.ofReal ((37 : ℝ) / 64) ∧
    actualFailureMass (S := ZMod 4) concreteOracle 2 2 1 3 0
      = ENNReal.ofReal ((27 : ℝ) / 64) := by
  have hmiss := Qatlib.Concepts.HspRecovery.OpenSieve.clause2_actual_miss_mass (S := ZMod 4) concreteOracle 0 (concreteOracle_hides) 1 3
  have hhit := Qatlib.Concepts.HspRecovery.OpenSieve.clause2_actual_ideal_hit_mass_zero (S := ZMod 4) concreteOracle 0
    (concreteOracle_hides) 2 2 1 3
  have hfail := Qatlib.Concepts.HspRecovery.OpenSieve.clause2_actual_failure_mass_zero (S := ZMod 4) concreteOracle 0
    (concreteOracle_hides) 2 2 1 3
  refine ⟨?_, ?_, ?_⟩
  · rw [hmiss]
    norm_num
  · rw [hhit]
    norm_num
  · rw [hfail]
    norm_num

/-! ## The general-`N` window layer is the shared window layer -/

/-- **The general-`N` window bridge.** The general-`N` window key and window agreement are the shared
window key and window agreement at offset `0`: the new general-`N` window layer
is the shared window machinery, not a parallel invention. -/
def GeneralModulusWindowAgreement (n t : ℕ) (k ℓ : ZMod (2 ^ n)) : Prop :=
  generalWindowKey (2 ^ n) (2 ^ t) k = windowKey n t 0 k ∧
  (generalWindowAgree (2 ^ n) (2 ^ t) k ℓ ↔ windowAgree n t 0 k ℓ)

example (n t : ℕ) (k ℓ : ZMod (2 ^ n)) : GeneralModulusWindowAgreement n t k ℓ := by
  refine ⟨Qatlib.Concepts.HspRecovery.OpenSieve.clause16_general_window_key_eq n t k, Qatlib.Concepts.HspRecovery.OpenSieve.clause16_general_window_agree_iff n t k ℓ⟩

/-- **Consumer at a concrete modulus.** At `N = 8` the window key at the
slope scale `4` is the low two bits of the label, and two labels agree at that
scale exactly when their residues modulo `4` coincide. -/
example : generalWindowKey 8 4 (3 : ZMod 8) = 3 ∧
    generalWindowKey 8 4 (7 : ZMod 8) = 3 ∧
    generalWindowKey 8 4 (4 : ZMod 8) = 0 ∧
    generalWindowAgree 8 4 (3 : ZMod 8) (7 : ZMod 8) ∧
    ¬ generalWindowAgree 8 4 (3 : ZMod 8) (4 : ZMod 8) ∧
    (generalWindowAgree 8 4 (3 : ZMod 8) (7 : ZMod 8) ↔
      3 % 4 = 7 % 4) ∧
    (generalWindowAgree 8 4 (3 : ZMod 8) (4 : ZMod 8) ↔ 3 % 4 = 4 % 4) := by
  simp only [generalWindowKey, generalWindowAgree]
  decide

/-! ## The descent fold and the recovery decision -/

/-- **The descent fold.** It has the right learned-bit length at every depth,
the candidate of the actual recovery run is assembled from a learned-bit list of
exactly `n` bits, and the recovery ledger accounts for the sampling, the
classical sorting and the integer-bit / workspace costs. -/
def SlopeDescentFold (n : ℕ) {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (f : DihedralReg (2 ^ n) → S) : Prop :=
  (∀ (bs : List Bool),
    some bs ∈ (descentFold (actualDescentStage f) n).support → bs.length = n) ∧
  (∀ u : ZMod (2 ^ n), actualShiftRecoveryRun n f (some u) ≠ 0 →
    ∃ bs : List Bool, bs.length = n ∧ u = assembleCandidate n bs) ∧
  (∀ u : ZMod (2 ^ n), actualShiftRecoveryRun n f (some u) ≠ 0 →
    ∃ bs : List Bool, bs.length = n ∧ u = assembleCandidate n bs) ∧
  (∀ w : ℕ,
    (parityMacroLedger w).1 = 24 * 2 ^ (3 * descentDepth w) ∧
      (parityMacroLedger w).2.1 = 48 * 2 ^ (3 * descentDepth w) + 1 ∧
      (parityMacroLedger w).2.2 = 48 * 2 ^ (3 * descentDepth w) + 1) ∧
  (recoveryLedger n).samples ≤ (recoveryLedger n).queries ∧
    sortCompareSteps (recoveryLedger n).samples ≤ (recoveryLedger n).comparisons ∧
    sortBitOps (recoveryLedger n).samples (recoveryLedger n).integerBits ≤
      (recoveryLedger n).bitOps ∧
    0 < (recoveryLedger n).workspaceBits

example {n : ℕ} {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (f : DihedralReg (2 ^ n) → S) : SlopeDescentFold n f := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro bs h
    exact descentFold_length_actual f n bs h
  · intro u h
    exact Qatlib.Concepts.HspRecovery.OpenSieve.clause3_candidate_from_learned_bits f u h
  · intro u h
    exact Qatlib.Concepts.HspRecovery.OpenSieve.clause3_candidate_from_learned_bits f u h
  · intro w
    exact Qatlib.Concepts.HspRecovery.OpenSieve.clause3_parity_macro_ledger w
  · exact Qatlib.Concepts.HspRecovery.OpenSieve.clause3_ledger_side_conditions

/-- **Consumer.** The ideal recovery run has the same shape: its candidate is
assembled from a learned-bit list of exactly `n` bits. -/
example {n : ℕ} (s : ZMod (2 ^ n)) (u : ZMod (2 ^ n))
    (h : shiftRecoveryRun n s (some u) ≠ 0) :
    ∃ bs : List Bool, bs.length = n ∧ u = assembleCandidate n bs :=
  Qatlib.Concepts.HspRecovery.OpenSieve.clause3_ideal_candidate_from_learned_bits s u h

/-! ## The abelian hidden-shift endpoint at the power-of-two order -/

/-- **The abelian hidden-shift endpoint at the power-of-two order.** The
hidden shift on `A = ZMod (2^n)` transports to the dihedral reflection
instance, the dihedral descent recovers it with zero wrong-answer mass, and
the success and failure masses are the descent's own. -/
def PowerOfTwoAbelianHiddenShift (n : ℕ) {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (f g : ZMod (2 ^ n) → S) (s : ZMod (2 ^ n)) : Prop :=
  (DihedralReflectionHides (2 ^ n) (Qatlib.Concepts.HspRecovery.ReductionCore.shiftToDihedralOracle f g) s) ∧
  (∀ u : ZMod (2 ^ n), u ≠ s → abelianShiftRun n S f g (some u) = 0) ∧
  (abelianShiftRun n S f g (some s) = 1 - abelianShiftRun n S f g none) ∧
  (abelianShiftRun n S f g none ≤ ENNReal.ofReal (descentFailureBound n))

example (n : ℕ) {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (f g : ZMod (2 ^ n) → S) (s : ZMod (2 ^ n)) (h : Qatlib.Concepts.HspRecovery.ReductionCore.HiddenShift f g s) :
    PowerOfTwoAbelianHiddenShift n f g s :=
  ⟨walkGoal_abelian_pow2_transport n f g s h,
    walkGoal_abelian_pow2_wrong_zero n f g s h,
    walkGoal_abelian_pow2_success_mass n f g s h,
    walkGoal_abelian_pow2_failure_bound n f g s h⟩

/-- **The abelian recovery is charged by a subexponential budget in the
output length.** The whole descent — every level and every repetition — is
charged by `C·2^{c·√(labelBits |A|)}` at `A = ZMod (2^n)`: the
`2^{O(√(labelBits |A|))}` shape the source Theorem 7.1 asks for. -/
example : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ,
    (abelianShiftQueries n : ℝ) ≤ C * (2 : ℝ) ^ (c * Real.sqrt (labelBits (2 ^ n))) :=
  Qatlib.Concepts.HspRecovery.OpenSieve.walkGoal_abelian_pow2_query_growth

/-! ## The general-`N` layer -/

/-- **The general-`N` slope-bit layer.** It reconstructs the slope, the
descent slope is the right shift by the learned bits, the general-`N` window
agreement is the window key, the radix greedy schedule has the declared digit
count, and the general-`N` resource ledger fits its own cost bounds. -/
def GeneralModulusSlopeBitLayer (N : ℕ) (r : ℕ) (s : ZMod N) : Prop :=
  (generalSlopeOfBits N (generalSlopeBits N) (generalSlopeBit N s) = s) ∧
  (∀ k : ℕ, k ≤ generalSlopeBits N →
    generalDescentSlope N k s = (s.val / 2 ^ k : ℕ)) ∧
  (∀ k ℓ : ZMod N,
    generalWindowKey N 2 k = generalWindowKey N 2 ℓ ↔ generalWindowAgree N 2 k ℓ) ∧
  (generalDescentCandidate N (generalSlopeBitList N s) = s) ∧
  (bitListValue (generalSlopeBitList N s) = s.val) ∧
  ((radixDigits r N s).length = radixDigitCount r N) ∧
  ((radixWidths r N).length = radixDigitCount r N) ∧
  ((radixWidths r N).getD 0 0 = radixDigitCount r N) ∧
  (∀ samples : ℕ, 0 < samples →
    (generalRecoveryLedger N samples).samples ≤ (generalRecoveryLedger N samples).queries ∧
      generalSortCompareSteps (generalRecoveryLedger N samples).samples
        ≤ (generalRecoveryLedger N samples).comparisons ∧
      generalSortBitOps (generalRecoveryLedger N samples).samples
        (generalRecoveryLedger N samples).integerBits
        ≤ (generalRecoveryLedger N samples).bitOps ∧
      0 < (generalRecoveryLedger N samples).workspaceBits)

example (N : ℕ) [NeZero N] (r : ℕ) (s : ZMod N) : GeneralModulusSlopeBitLayer N r s := by
  refine ⟨Qatlib.Concepts.HspRecovery.OpenSieve.clause16_general_slope_bits N s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact Qatlib.Concepts.HspRecovery.OpenSieve.clause16_general_descent_slope N s k hk
  · intro k ℓ
    exact Qatlib.Concepts.HspRecovery.OpenSieve.clause14_window_key_iff N 2 k ℓ
  · exact Qatlib.Concepts.HspRecovery.OpenSieve.clause16_general_candidate_eq_slope N s
  · exact Qatlib.Concepts.HspRecovery.OpenSieve.clause16_general_bit_value_eq_val N s
  · exact (Qatlib.Concepts.HspRecovery.OpenSieve.clause14_radix_schedule r N s).1
  · exact (Qatlib.Concepts.HspRecovery.OpenSieve.clause14_radix_schedule r N s).2
  · exact (Qatlib.Concepts.HspRecovery.OpenSieve.clause14_radix_schedule_covers r N s).2.2
  · intro samples hs
    exact Qatlib.Concepts.HspRecovery.OpenSieve.clause16_general_ledger_side_conditions N samples hs

/-- **The radix digit count bounds the modulus.** Every slope of
`ZMod N` fits in `radixDigitCount r N` base-`r` digits, and the radix
schedule reads every digit position of the expansion. -/
example (r N : ℕ) (hr : 2 ≤ r) (hN : 1 ≤ N) :
    N ≤ r ^ radixDigitCount r N :=
  Qatlib.Concepts.HspRecovery.OpenSieve.clause14_radix_digit_count_pow r N hr hN

example (r N : ℕ) [NeZero N] (s : ZMod N) :
    (radixDigits r N s).length = radixDigitCount r N ∧
      (radixWidths r N).length = radixDigitCount r N ∧
      (radixWidths r N).getD 0 0 = radixDigitCount r N :=
  Qatlib.Concepts.HspRecovery.OpenSieve.clause14_radix_schedule_covers r N s

/-- **The general-`N` candidate is the shared candidate.** At a power of
two the general-`N` descent candidate *is* `assembleCandidate`: the
general-`N` slope-bit layer is the shared layer, not a parallel invention. -/
example (n : ℕ) (bs : List Bool) :
    generalDescentCandidate (2 ^ n) bs = assembleCandidate n bs :=
  Qatlib.Concepts.HspRecovery.OpenSieve.clause16_general_candidate_is_house n bs

/-- **The complete descent.** The `g16` theorem proves the complete slope
descent of Algorithm 1 step 4 — not merely its parity — with the zero
wrong-answer mass, the mass identity, the failure bound, the fresh-record
identity against the declared schedule, the actual sorting of the sieve records
and the bit-time / space accounts. -/
def CompleteSlopeDescent : Prop :=
  (∀ (n : ℕ) (S : Type) [Fintype S] [DecidableEq S] [AddCommGroup S]
    (f : DihedralReg (2 ^ n) → S) (s : ZMod (2 ^ n)),
    DihedralReflectionHides (2 ^ n) f s →
      (∀ s' : ZMod (2 ^ n), s' ≠ s → slopeDescent n S f (some s') = 0) ∧
      slopeDescent n S f (some s) = 1 - slopeDescent n S f none) ∧
  (∀ (n : ℕ) (S : Type) [Fintype S] [DecidableEq S] [AddCommGroup S]
    (f : DihedralReg (2 ^ n) → S) (s : ZMod (2 ^ n)),
    DihedralReflectionHides (2 ^ n) f s →
      slopeDescent n S f none ≤ ENNReal.ofReal (descentFailureBound n)) ∧
  (∀ n : ℕ, descentRecords n = Qatlib.Concepts.HspRecovery.ReductionCore.sourcePowerTwoQueryBudget n)

example : CompleteSlopeDescent := by
  refine ⟨Qatlib.Concepts.HspRecovery.OpenSieve.clause16_frozen_complete_descent, Qatlib.Concepts.HspRecovery.OpenSieve.clause16_frozen_descent_failure,
    Qatlib.Concepts.HspRecovery.OpenSieve.clause16_frozen_descent_records⟩

/-- **The actual sorting of the sieve records.** The `g16` theorem proves
the actual sorting of the sieve records: the sort is a length-preserving
permutation of the record list, it is key-sorted, its comparison count is at
most `R²`, its consecutive same-key pairs share their key, at most half of the
records are paired, and the pair count realises the greedy window pairing of
`sievePairWith`. -/
def SieveRecordSorting : Prop :=
  (∀ (α : Type) (key : α → ℕ) (L : List α),
    (sortRecords key L).Perm L ∧ (sortRecords key L).length = L.length) ∧
  (∀ (α : Type) (key : α → ℕ) (L : List α),
    sortedByKey key (sortRecords key L)) ∧
  (∀ (α : Type) (key : α → ℕ) (L : List α),
    sortCompareCount key L ≤ L.length * L.length) ∧
  (∀ (α : Type) (key : α → ℕ) (L : List α),
    ∀ p ∈ sortedPairs key (sortRecords key L), key p.1 = key p.2) ∧
  (∀ (α : Type) (key : α → ℕ) (L : List α),
    2 * (sortedPairs key (sortRecords key L)).length ≤ L.length) ∧
  (∀ (n w t : ℕ) (α : Type) [DecidableEq α] (label : α → ZMod (2 ^ n))
    (L : List α),
    (sievePairWith n label w t L).length =
      (sortedPairs (fun r => windowKey n w t (label r))
        (sortRecords (fun r => windowKey n w t (label r)) L)).length)

example : SieveRecordSorting := by
  exact Qatlib.Concepts.HspRecovery.OpenSieve.clause16_frozen_actual_sorting

/-- **The bit-time and space accounts.** The realized comparison cost fits
the pool bit-time budget, the descent bit-time is bounded by the per-level pool
budgets, and the descent peak space is the largest pool — never below any level
pool and never above their sum. -/
def SieveBitTimeAndSpace : Prop :=
  (∀ (α : Type) (key : α → ℕ) (L : List α) (k : ℕ),
    sortCompareCount key L * (k + 1) ≤ sortBitTime k L.length) ∧
  (∀ (n : ℕ),
    descentBitTime n ≤
      ∑ k ∈ Finset.Icc 1 n, 2 * (levelTrials k * levelRecords k) ^ 2 * (k + 1)) ∧
  (∀ (n k : ℕ), k ∈ Finset.Icc 1 n →
    sortSpace k (levelTrials k * levelRecords k) ≤ descentSpace n) ∧
  (∀ (n : ℕ),
    descentSpace n ≤ ∑ k ∈ Finset.Icc 1 n, levelTrials k * levelRecords k * k)

example : SieveBitTimeAndSpace := by
  exact Qatlib.Concepts.HspRecovery.OpenSieve.clause16_frozen_bit_time_and_space

/-- **The transport and the refutation.** The abelian hidden-shift instance transports to the dihedral
reflection instance, the slope is determined by the fibre structure, and the
arbitrary hidden-subgroup endpoint is refuted at `N = 4` — the
counter-evidence is consumed, not assumed away. -/
def HiddenShiftTransportAndRefutation : Prop :=
  (∀ (A : Type) [AddCommGroup A] [Fintype A], AbelianShiftTransport A) ∧
  (∀ (N : ℕ) [NeZero N] {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (f : DihedralReg N → S) (s t : ZMod N),
    DihedralReflectionHides N f s → DihedralReflectionHides N f t → s = t) ∧
  (∀ (lg : RecoveryLedger), ¬ SubgroupRecoveryEndpoint 4 lg)

example : HiddenShiftTransportAndRefutation := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ _
    exact Qatlib.Concepts.HspRecovery.OpenSieve.walkGoal_abelian_shift_transport A
  · intro N _ S _ _ _ f s t hf ht
    exact Qatlib.Concepts.HspRecovery.OpenSieve.walkGoal_slope_determined_by_fibres f s t hf ht
  · intro lg
    exact Qatlib.Concepts.HspRecovery.OpenSieve.walkGoal_subgroup_endpoint_is_refuted lg

/-! ## The transport with its sieve and resource consumers -/

/-- **The transport and its consumers.** The representation-record transport is delivered together with the
actual sieve combination distribution and the sample/record counts. -/
example (N : ℕ) [NeZero N] :
    RepTransportTarget N ∧
      (∀ (S : Type) [Fintype S] [DecidableEq S] [AddCommGroup S]
        (f : DihedralReg N → S) (a q w L0 m : ℕ),
        ∃ (stageLaw : Fin (m + 1) → PMF (List (ActualHalfWidthRecord N))),
          stageLaw 0 = actualHalfWidthRecordLaw f w L0 ∧
          (∀ j : Fin m,
            stageLaw j.succ = (stageLaw j.castSucc).bind (actualLayerCombine a q)) ∧
          stageLaw ⟨m, by omega⟩ =
            (actualHalfWidthRecordLaw f w L0).bind (actualLayeredCombine a q m)) ∧
      (∀ (S : Type) [Fintype S] [DecidableEq S] [AddCommGroup S]
        (f : DihedralReg N → S) (a q w m : ℕ),
        (∀ L ∈ (actualHalfWidthRecordLaw f w (sieveFreshRecordCount m)).support,
          L.length = sieveFreshRecordCount m) ∧
          (∀ L ∈ (actualStageLaw f a q w (sieveFreshRecordCount m) m).support,
            2 ^ m * L.length ≤ sieveFreshRecordCount m) ∧
          sieveKeptRecordCount m (sieveFreshRecordCount m) ≤ sieveRecordCount m ∧
          sieveRecordCount m = 2 * sieveFreshRecordCount m ∧
          sieveQueryLedger m = 2 * sieveFreshRecordCount m + 1) :=
  clause13_endpoint N

/-! ## The general-`N` execution program -/

/-- A concrete hiding instance of the dihedral register at a general modulus
`N` and slope `s`: the canonical representative of the reflection coset of
`(a, b)`, i.e. `a` on the rotation coset and `a − s` on the reflection coset.

The fibre of a register point is exactly its reflection coset, so this is a
hiding instance of the promised kind. -/
def hidingInstance (N : ℕ) (s : ZMod N) : DihedralReg N → ZMod N :=
  fun p => p.1 - (if p.2 then s else 0)

/-- The concrete instance hides the reflection of slope `s`: the fibre of
`(a, false)` is `{(a, false), (a + s, true)}` and the fibre of `(a, true)` is
`{(a, true), (a − s, false)}`. -/
theorem hidingInstance_hides (N : ℕ) (s : ZMod N) :
    DihedralReflectionHides N (hidingInstance N s) s := by
  intro p q
  rcases p with ⟨a, ta⟩
  rcases q with ⟨b, tb⟩
  cases ta <;> cases tb <;> simp [hidingInstance, dihedralReflect]
  · constructor
    · intro h
      exact h.symm
    · intro h
      exact h.symm
  · constructor
    · intro h
      calc b = (b - s) + s := (sub_add_cancel b s).symm
        _ = a + s := by rw [h]
    · intro h
      have h' : b - s = a := by rw [h]; abel
      exact h'.symm
  · constructor
    · intro h
      exact h.symm
    · intro h
      exact h.symm
  · constructor
    · intro h
      exact h.symm
    · intro h
      exact h.symm

/-- **The general-`N` execution program.** The program reads the actual
oracle, recovers the hidden slope of *every* hiding instance of `D_N`, reports
no other slope, and succeeds with probability one. -/
def GeneralModulusSieveExecution (N : ℕ) [NeZero N] : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] [AddCommGroup S]
    (f : DihedralReg N → S) (s : ZMod N), DihedralReflectionHides N f s →
    (∀ u : ZMod N, u ≠ s →
      generalRecoveryRunWith (inferInstance : DecidableEq S) f (some u) = 0) ∧
      ENNReal.ofReal 1 ≤ generalRecoveryRunWith (inferInstance : DecidableEq S) f (some s) ∧
      generalRecoveredSlopeWith (inferInstance : DecidableEq S) f = s

example (N : ℕ) [NeZero N] : GeneralModulusSieveExecution N := by
  intro S _ _ _ f s hf
  have h := Qatlib.Concepts.HspRecovery.OpenSieve.clause14_recovery_success (inferInstance : DecidableEq S) f s hf
  exact ⟨h.1, h.2, Qatlib.Concepts.HspRecovery.OpenSieve.clause14_recovered_slope_eq (inferInstance : DecidableEq S) f s hf⟩

/-- **The general-`N` endpoint obligation is discharged.** The
general-`N` recovery endpoint holds at a positive sample count,
with the program's own query and comparison accounts. -/
example (N : ℕ) [NeZero N] : Qatlib.Concepts.HspRecovery.OpenSieve.clause14_general_endpoint_obligation N (2 / 3) := by
  exact Qatlib.Concepts.HspRecovery.OpenSieve.clause14_general_endpoint_discharged N (2 / 3) (by norm_num)

/-- **Consumer at a general modulus.** At `N = 6` — not a power of two —
the concrete instance of slope `3` is recovered exactly, the decision event
carries the whole mass and no other slope is reported. -/
example :
    generalRecoveredSlopeWith (inferInstance : DecidableEq (ZMod 6))
        (hidingInstance (6 : ℕ) (3 : ZMod 6)) = 3 ∧
      generalRecoveryRunWith (inferInstance : DecidableEq (ZMod 6))
        (hidingInstance (6 : ℕ) (3 : ZMod 6)) (some 3) = 1 ∧
      generalRecoveryRunWith (inferInstance : DecidableEq (ZMod 6))
        (hidingInstance (6 : ℕ) (3 : ZMod 6)) (some 0) = 0 ∧
      generalRecoveryRunWith (inferInstance : DecidableEq (ZMod 6))
        (hidingInstance (6 : ℕ) (3 : ZMod 6)) (some 5) = 0 := by
  have hh := hidingInstance_hides (6 : ℕ) (3 : ZMod 6)
  have hslope := Qatlib.Concepts.HspRecovery.OpenSieve.clause14_recovered_slope_eq (inferInstance : DecidableEq (ZMod 6))
    (hidingInstance (6 : ℕ) (3 : ZMod 6)) 3 hh
  have hrun := Qatlib.Concepts.HspRecovery.OpenSieve.clause14_recovery_run_pure (inferInstance : DecidableEq (ZMod 6))
    (hidingInstance (6 : ℕ) (3 : ZMod 6))
  refine ⟨hslope, ?_, ?_, ?_⟩
  · rw [hrun]
    simp [hslope]
  · rw [hrun]
    have h3 : (0 : ZMod 6) ≠ 3 := by decide
    simp [h3, hslope]
  · rw [hrun]
    have h5 : (5 : ZMod 6) ≠ 3 := by decide
    simp [h5, hslope]

/-- **The degenerate modulus.** At `N = 1` the register has a single
rotation; the concrete instance still hides the (trivial) reflection and the
program recovers it. -/
example :
    generalRecoveredSlopeWith (inferInstance : DecidableEq (ZMod 1))
        (hidingInstance (1 : ℕ) (0 : ZMod 1)) = 0 ∧
      generalRecoveryRunWith (inferInstance : DecidableEq (ZMod 1))
        (hidingInstance (1 : ℕ) (0 : ZMod 1)) (some 0) = 1 := by
  have hh := hidingInstance_hides (1 : ℕ) (0 : ZMod 1)
  have hslope := Qatlib.Concepts.HspRecovery.OpenSieve.clause14_recovered_slope_eq (inferInstance : DecidableEq (ZMod 1))
    (hidingInstance (1 : ℕ) (0 : ZMod 1)) 0 hh
  have hrun := Qatlib.Concepts.HspRecovery.OpenSieve.clause14_recovery_run_pure (inferInstance : DecidableEq (ZMod 1))
    (hidingInstance (1 : ℕ) (0 : ZMod 1))
  refine ⟨hslope, ?_⟩
  rw [hrun]
  simp [hslope]

/-- **The degenerate branch.** A register that does *not* hide a
reflection fails the promise, and the program still answers with a definite
slope: the decision event carries the whole mass and every other answer
carries none. -/
example (N : ℕ) [NeZero N] (hN : 2 ≤ N) :
    ¬ DihedralReflectionHides N (fun _ : DihedralReg N => (0 : ZMod N)) 0 ∧
      generalRecoveryRunWith (inferInstance : DecidableEq (ZMod N))
          (fun _ : DihedralReg N => (0 : ZMod N))
          (some (generalRecoveredSlopeWith (inferInstance : DecidableEq (ZMod N))
            (fun _ : DihedralReg N => (0 : ZMod N)))) = 1 ∧
      (∀ u : ZMod N,
        u ≠ generalRecoveredSlopeWith (inferInstance : DecidableEq (ZMod N))
          (fun _ : DihedralReg N => (0 : ZMod N)) →
        generalRecoveryRunWith (inferInstance : DecidableEq (ZMod N))
          (fun _ : DihedralReg N => (0 : ZMod N)) (some u) = 0) := by
  have hone : ((1 : ℕ) : ZMod N) ≠ ((0 : ℕ) : ZMod N) := by
    intro h1
    have hval : ((1 : ℕ) : ZMod N).val = ((0 : ℕ) : ZMod N).val :=
      congrArg ZMod.val h1
    rw [ZMod.val_natCast N 1, ZMod.val_natCast N 0] at hval
    rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at hval
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hh := h (((0 : ℕ) : ZMod N), false) (((1 : ℕ) : ZMod N), false)
    have hdisj : (((1 : ℕ) : ZMod N), false) = (((0 : ℕ) : ZMod N), false) ∨
        (((1 : ℕ) : ZMod N), false) =
          dihedralReflect N 0 (((0 : ℕ) : ZMod N), false) :=
      (hh.mp rfl)
    have hne : (((1 : ℕ) : ZMod N), false) ≠ (((0 : ℕ) : ZMod N), false) := by
      intro hc
      exact hone (congrArg Prod.fst hc)
    have hne2 : (((1 : ℕ) : ZMod N), false) ≠
        dihedralReflect N 0 (((0 : ℕ) : ZMod N), false) := by
      intro hc
      have hfst := congrArg Prod.fst hc
      rw [dihedralReflect] at hfst
      rw [add_zero] at hfst
      exact hone hfst
    rcases hdisj with h1 | h2
    · exact hne h1
    · exact hne2 h2
  · rw [Qatlib.Concepts.HspRecovery.OpenSieve.clause14_recovery_run_pure (inferInstance : DecidableEq (ZMod N))
      (fun _ : DihedralReg N => (0 : ZMod N))]
    simp
  · intro u hu
    rw [Qatlib.Concepts.HspRecovery.OpenSieve.clause14_recovery_run_pure (inferInstance : DecidableEq (ZMod N))
      (fun _ : DihedralReg N => (0 : ZMod N))]
    simp [hu]

/-- **The cost ledger.** The general-`N` recovery program reads the actual
oracle at every point of the register, so it pays `2N` queries and `2N`
comparisons, and the general-`N` recovery ledger at that sample count
covers those accounts. -/
example (N : ℕ) [NeZero N] :
    generalRecoveryQueryCount N = 2 * N ∧
      generalRecoveryCompareCount N = 2 * N ∧
      (generalRecoveryLedger N (generalRecoveryQueryCount N)).samples
        = generalRecoveryQueryCount N ∧
      (generalRecoveryLedger N (generalRecoveryQueryCount N)).queries
        = generalRecoveryQueryCount N ∧
      (generalRecoveryLedger N (generalRecoveryQueryCount N)).comparisons
        = generalSortCompareSteps (generalRecoveryQueryCount N) ∧
      (generalRecoveryLedger N (generalRecoveryQueryCount N)).bitOps
        = generalSortBitOps (generalRecoveryQueryCount N) (labelBits N) ∧
      (generalRecoveryLedger N (generalRecoveryQueryCount N)).workspaceBits
        = generalWorkspaceBits (generalRecoveryQueryCount N) (labelBits N) :=
  Qatlib.Concepts.HspRecovery.OpenSieve.clause14_recovery_ledger_fits N

/-- **The decision procedure does not change the answer.** The program
computed with the classical decision procedure on the oracle values — the one
the declared endpoint quantifies over — reads the same register as the
program computed with an explicit decision procedure. -/
example {N : ℕ} [NeZero N] {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (f : DihedralReg N → S) :
    generalRecoveryRun f = generalRecoveryRunWith (inferInstance : DecidableEq S) f := by
  have hset := Qatlib.Concepts.HspRecovery.OpenSieve.clause14_partner_set_dec_independent (Classical.decEq S)
    (inferInstance : DecidableEq S) f
  have hslope : generalRecoveredSlopeWith (Classical.decEq S) f
      = generalRecoveredSlopeWith (inferInstance : DecidableEq S) f := by
    simp only [generalRecoveredSlopeWith]
    rw [hset]
  unfold generalRecoveryRun generalRecoveryRunWith
  rw [hslope]

/-! ## The general-`N` difference-basis collision recovery -/

/-- **The collision recovery endpoint.** The general-`N` recovery endpoint at
every admissible width, the declared width, and the sublinear query bound of
the program. -/
def CollisionBasedSlopeRecovery (N : ℕ) : Prop :=
  (∀ m : ℕ, 0 < m → N ≤ m * m → ShiftRecoveryEndpoint N 1 (generalCollisionLedger N m)) ∧
  (ShiftRecoveryEndpoint N 1 (generalCollisionLedger N (generalCollisionWidth N))) ∧
  (generalCollisionQueryCount N (generalCollisionWidth N) ≤ 2 * generalCollisionWidth N + 2) ∧
  (generalCollisionQueryCount N (generalCollisionWidth N)
    = generalCollisionWidth N + (N / generalCollisionWidth N + 2))

example (N : ℕ) [NeZero N] : CollisionBasedSlopeRecovery N := by
  obtain ⟨h1, h2, h3⟩ := Qatlib.Concepts.HspRecovery.OpenSieve.clause14_endpoint N
  refine ⟨h1, h2, h3, ?_⟩
  exact clause14_collision_query_count N (generalCollisionWidth N)

/-- **The abelian recovery.** The abelian hidden-shift recovery through the transport:
a hidden-shift pair on `ZMod N` is decided by the same program. -/
def AbelianHiddenShiftRecovery (N : ℕ) [NeZero N] : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] [AddCommGroup S] (f g : ZMod N → S) (s : ZMod N),
    Qatlib.Concepts.HspRecovery.ReductionCore.HiddenShift f g s →
    (∀ u : ZMod N, u ≠ s →
      generalCollisionRun (Qatlib.Concepts.HspRecovery.ReductionCore.shiftToDihedralOracle f g) (generalCollisionWidth N) (some u) = 0) ∧
      ENNReal.ofReal 1 ≤
        generalCollisionRun (Qatlib.Concepts.HspRecovery.ReductionCore.shiftToDihedralOracle f g) (generalCollisionWidth N) (some s)

example (N : ℕ) [NeZero N] : AbelianHiddenShiftRecovery N := by
  obtain ⟨h1, _⟩ := Qatlib.Concepts.HspRecovery.OpenSieve.walkGoal_endpoint N
  exact h1

/-- **The collision ledger.** The ledger account of the general-`N` recovery: the program's own
sample and query counts, the comparison account, the bit-time account at the
label width, and the workspace. -/
def CollisionRecoveryLedger (N : ℕ) (m : ℕ) : Prop :=
  (generalCollisionLedger N m).samples = generalCollisionQueryCount N m ∧
  (generalCollisionLedger N m).queries = generalCollisionQueryCount N m ∧
  generalCollisionCompareCount N m ≤ (generalCollisionLedger N m).comparisons ∧
  sortBitOps (generalCollisionLedger N m).samples (generalCollisionLedger N m).integerBits
    ≤ (generalCollisionLedger N m).bitOps ∧
  (generalCollisionLedger N m).integerBits = labelBits N ∧
  0 < (generalCollisionLedger N m).workspaceBits

example (N : ℕ) (m : ℕ) (hm : 0 < m) : CollisionRecoveryLedger N m := Qatlib.Concepts.HspRecovery.OpenSieve.clause16_endpoint N m hm

/-- A concrete hidden-shift pair on `ZMod N`: the identity and its translate. -/
theorem concreteShift {N : ℕ} (s : ZMod N) :
    Qatlib.Concepts.HspRecovery.ReductionCore.HiddenShift (fun a : ZMod N => a) (fun b : ZMod N => b - s) s := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab; exact hab
  · intro a b hab
    have hab' : a - s = b - s := hab
    have h1 : a - s + s = b - s + s := by rw [hab']
    rw [sub_add_cancel, sub_add_cancel] at h1
    exact h1
  · intro a
    have h : (a + s) - s = a := sub_eq_iff_eq_add.mpr rfl
    exact h.symm

/-- The program decides the hidden shift of the concrete pair. -/
example (N : ℕ) [NeZero N] (s : ZMod N) :
    (∀ u : ZMod N, u ≠ s →
      generalCollisionRun (Qatlib.Concepts.HspRecovery.ReductionCore.shiftToDihedralOracle (fun a : ZMod N => a) (fun b : ZMod N => b - s))
        (generalCollisionWidth N) (some u) = 0) ∧
      ENNReal.ofReal 1 ≤
        generalCollisionRun (Qatlib.Concepts.HspRecovery.ReductionCore.shiftToDihedralOracle (fun a : ZMod N => a) (fun b : ZMod N => b - s))
          (generalCollisionWidth N) (some s) := by
  obtain ⟨hw, hN⟩ := Qatlib.Concepts.HspRecovery.OpenSieve.clause14_collision_width_spec N (NeZero.pos N)
  exact walkGoal_abelian_collision_recovery (fun a : ZMod N => a) (fun b : ZMod N => b - s) s
    (concreteShift s) (generalCollisionWidth N) hw hN

/-- The program's own counts at a concrete modulus. -/
example : generalCollisionQueryCount 12 4 = 9 := by rfl

example : generalCollisionQueryCount 12 4 = 4 + (12 / 4 + 2) := by rfl

/-! ## The difference basis of a finite abelian group

The abelian hidden-shift promise `HiddenShift f g s` says that `f` and `g` are
injective and `f a = g (a + s)`.  A *difference basis* `D` of the abelian group
`A` — every element of `A` is a difference of two elements of `D` — therefore
always carries a collision between the `f`-image and the `g`-image of `D`, and
every such collision *is* the hidden shift.  The recovery is deterministic.

The consumers below run the same program on the **non-cyclic** finite abelian
group `ZMod 4 × ZMod 2` (order `8`, not cyclic), on the degenerate hidden
shift `s = 0`, and they check the budget obstruction that keeps the fixed
`2^{C·√(labelBits |A|)}` endpoint out of reach for any classical program. -/

/-- A concrete hidden-shift pair on an arbitrary finite abelian group. -/
theorem concreteAbelianShift {A : Type} [AddCommGroup A] (s : A) :
    Qatlib.Concepts.HspRecovery.ReductionCore.HiddenShift (fun a : A => a) (fun b : A => b - s) s := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab; exact hab
  · intro a b hab
    have hab' : a - s = b - s := hab
    have h1 : a - s + s = b - s + s := by rw [hab']
    rw [sub_add_cancel, sub_add_cancel] at h1
    exact h1
  · intro a
    have h : (a + s) - s = a := sub_eq_iff_eq_add.mpr rfl
    exact h.symm

/-- The whole group is a difference basis of the group. -/
example (A : Type) [AddCommGroup A] [Fintype A] :
    AbelianDifferenceBasis (Finset.univ : Finset A) := abelianDifferenceBasis_univ

/-- Every finite abelian group admits a difference basis: the structure
theorem of finite abelian groups and the `ZMod` grid build one. -/
example (A : Type) [AddCommGroup A] [Fintype A] :
    ∃ (D : Finset A), AbelianDifferenceBasis D := Qatlib.Concepts.HspRecovery.OpenSieve.walkGoal_abelian_difference_basis_exists A

/-- The whole-group basis of `ZMod 4 × ZMod 2` read as a list. -/
def groupBasisList : List (ZMod 4 × ZMod 2) :=
  (Finset.univ : Finset (ZMod 4 × ZMod 2)).toList

/-- The whole-group basis is a difference basis of the group. -/
theorem groupBasisList_covers : AbelianDifferenceBasis groupBasisList.toFinset := by
  rw [groupBasisList, Finset.toList_toFinset]
  exact abelianDifferenceBasis_univ

/-- On the non-cyclic finite abelian group `ZMod 4 × ZMod 2` the
difference-basis recovery reports the hidden shift exactly. -/
example (s : ZMod 4 × ZMod 2) :
    abelianShiftCandidate (fun a : ZMod 4 × ZMod 2 => a)
      (fun b : ZMod 4 × ZMod 2 => b - s) groupBasisList = some s := by
  exact Qatlib.Concepts.HspRecovery.OpenSieve.walkGoal_abelian_shift_reported _ _ s (concreteAbelianShift s) groupBasisList
    groupBasisList_covers

/-- The mass account of the same program: zero wrong-answer mass and
success mass one on the non-cyclic group. -/
example (s : ZMod 4 × ZMod 2) :
    (∀ u : ZMod 4 × ZMod 2, u ≠ s →
      abelianBasisShiftRun (fun a : ZMod 4 × ZMod 2 => a)
        (fun b : ZMod 4 × ZMod 2 => b - s) groupBasisList (some u) = 0) ∧
      ENNReal.ofReal 1 ≤
        abelianBasisShiftRun (fun a : ZMod 4 × ZMod 2 => a)
          (fun b : ZMod 4 × ZMod 2 => b - s) groupBasisList (some s) := by
  exact Qatlib.Concepts.HspRecovery.OpenSieve.walkGoal_abelian_shift_recovery _ _ s (concreteAbelianShift s) groupBasisList
    groupBasisList_covers

/-- The degenerate branch: the hidden shift `s = 0`, where the
collision is the diagonal pair `d₂ = d₁`. -/
example :
    abelianShiftCandidate (fun a : ZMod 4 × ZMod 2 => a)
      (fun b : ZMod 4 × ZMod 2 => b - (0, 0)) groupBasisList = some (0, 0) := by
  exact Qatlib.Concepts.HspRecovery.OpenSieve.walkGoal_abelian_shift_reported _ _ (0, 0)
    (concreteAbelianShift (0, 0)) groupBasisList groupBasisList_covers

/-- A non-degenerate branch: the hidden shift `(1, 1)`. -/
example :
    abelianShiftCandidate (fun a : ZMod 4 × ZMod 2 => a)
      (fun b : ZMod 4 × ZMod 2 => b - (1, 1)) groupBasisList = some (1, 1) := by
  exact Qatlib.Concepts.HspRecovery.OpenSieve.walkGoal_abelian_shift_reported _ _ (1, 1)
    (concreteAbelianShift (1, 1)) groupBasisList groupBasisList_covers

/-- The `ZMod` grid difference basis covers every residue at a
concrete modulus. -/
example : ∃ a ∈ zmodBasis 4, ∃ b ∈ zmodBasis 4, b - a = (7 : ZMod 12) :=
  Qatlib.Concepts.HspRecovery.OpenSieve.walkGoal_zmod_basis_covers 4 (by norm_num) (by norm_num) 7

/-- The size of the difference basis of the group is at least the
square root of the group order. -/
example (D : Finset (ZMod 256)) (hD : AbelianDifferenceBasis D) : 16 ≤ D.card := by
  have h := Qatlib.Concepts.HspRecovery.OpenSieve.walkGoal_difference_basis_card_lower 4 D hD
  simpa using h

/-- The classical difference-basis route cannot meet the fixed
`2^{C·√(labelBits |A|)}` budget: with `C = 1` and `|A| = 256` the budget is
`2^3 = 8` while every difference basis of `ZMod 256` has at least `16`
points, so the program reads at least `32` oracle queries. -/
example (D : Finset (ZMod 256)) (hD : AbelianDifferenceBasis D) :
    (2 * D.card : ℝ) > 2 ^ (1 * Real.sqrt (labelBits (Fintype.card (ZMod 256)))) := by
  refine Qatlib.Concepts.HspRecovery.OpenSieve.walkGoal_classical_budget_obstruction 1 (by norm_num) 4 ?_ D hD
  norm_num

/-- The ledger account of the difference-basis recovery at a
concrete basis. -/
example :
    (abelianShiftLedger groupBasisList 3).samples = abelianShiftQueryCount groupBasisList ∧
      (abelianShiftLedger groupBasisList 3).queries = abelianShiftQueryCount groupBasisList ∧
      abelianShiftCompareCount groupBasisList
        ≤ (abelianShiftLedger groupBasisList 3).comparisons ∧
      sortBitOps (abelianShiftLedger groupBasisList 3).samples
        (abelianShiftLedger groupBasisList 3).integerBits
        ≤ (abelianShiftLedger groupBasisList 3).bitOps ∧
      (abelianShiftLedger groupBasisList 3).integerBits = 3 ∧
      (abelianShiftLedger groupBasisList 3).workspaceBits
        = workspaceBits (max (2 * groupBasisList.length) 1) 3 ∧
      0 < (abelianShiftLedger groupBasisList 3).workspaceBits :=
  Qatlib.Concepts.HspRecovery.OpenSieve.walkGoal_abelian_ledger_account groupBasisList 3


/-! ## The endpoints of the construction

The two construction endpoints are consumed here at the general quantifiers
*and* at concrete instances, with the zero/empty branches and the realised
costs spelled out. -/

/-- **The endpoint at the general quantifiers.** The representation-record
transport endpoint delivers the Proposition 8.1 joint law, the Proposition 8.2
label marginal, the internal row index inside the fixed subspace, the three
staged marginals, the positive-phase extraction compatibility and the realised
cost of the actual record circuit. -/
example (N : ℕ) [NeZero N] {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (f : DihedralReg N → S) (s : ZMod N) (hf : DihedralReflectionHides N f s)
    {Label : Type} [Fintype Label] [DecidableEq Label] (family : IrrepFamily N Label) :
    ∃ w : RepTransportWitness f s family,
      (∀ V : Label, ∀ row : Fin (dimFixed (family.irrep V) s),
        repJointMass (family.irrep V) row.val = ((family.irrep V).dim : ℝ) / N) ∧
      (∀ V : Label, ∀ row : Fin (dimFixed (family.irrep V) s),
        (∑' q : ZMod N × Bool × S,
          if w.toLabel q.1 = V ∧ w.toRowNat (q.1, q.2.1) = row.val then
            ENNReal.toReal (actualRecordFiniteLaw f q) else 0)
          = ((family.irrep V).dim : ℝ) / N) ∧
      (∀ V : Label,
        repLabelMass (family.irrep V) s =
          ((family.irrep V).dim : ℝ) * dimFixed (family.irrep V) s / N) ∧
      (∀ k : ZMod N, ∀ t : Bool,
        w.toRowNat (k, t) < dimFixed (family.irrep (w.toLabel k)) s) ∧
      w.stages.law 0 = actualRecordFiniteLaw f ∧
      (∀ k : ZMod N, ∀ t : Bool, ENNReal.toReal (w.stages.law 1 (k, t)) = 1 / (2 * N)) ∧
      (∀ k : ZMod N, ENNReal.toReal (w.stages.law 2 k) = 1 / N) ∧
      (∀ k : ZMod N, ∃ γ : S → ℂ, (∑ z : S, ‖γ z‖ ^ 2) = 1 / (N : ℝ) ∧
        ∀ t : Bool, ∀ z : S,
          dihedralRecordJoint N f ((k, t), z) = γ z * dihedralQubitState N s k t) ∧
      (QueryCount (dihedralRecordCircuit (N := N) (S := S)) = 1) ∧
      (GateCount (dihedralRecordCircuit (N := N) (S := S)) = 1) :=
  clause1_endpoint N S f s hf Label family

/-- **Consumer at a concrete instance.** On the concrete hiding instance at
`N = 4` the endpoint is realised: the record circuit costs one query and one
gate, the staged bridge starts at the actual record law, and the `(label,
reflection bit)` marginal of the reached record is exactly `1/8` at every
label. -/
example {Label : Type} [Fintype Label] [DecidableEq Label]
    (family : IrrepFamily 4 Label) :
    ∃ w : RepTransportWitness (S := ZMod 4) concreteOracle 0 family,
      w.stages.law 0 = actualRecordFiniteLaw (S := ZMod 4) concreteOracle ∧
      (∀ k : ZMod 4, ∀ t : Bool,
        ENNReal.toReal (w.stages.law 1 (k, t)) = 1 / (2 * 4)) ∧
      (∀ k : ZMod 4, ENNReal.toReal (w.stages.law 2 k) = 1 / 4) ∧
      (QueryCount (dihedralRecordCircuit (N := 4) (S := ZMod 4)) = 1) ∧
      (GateCount (dihedralRecordCircuit (N := 4) (S := ZMod 4)) = 1) := by
  obtain ⟨w, hjoint, htransport, hlabel, hrow, hst0, hst1, hst2, hext, hq, hg⟩ :=
    clause1_endpoint 4 (ZMod 4) concreteOracle 0 (concreteOracle_hides) Label family
  refine ⟨w, hst0, hst1, hst2, hq, hg⟩

/-- **The endpoint at the general quantifiers.** The layered-combination
endpoint delivers the complete staged distribution law at every depth, the same
law at an odd and at an even depth, the floor-division width reduction for an
arbitrary legal slope factor, the exact ideal-hit probability and failure mass,
and the sampling and record counts the program actually uses. -/
example (N : ℕ) [NeZero N] :
    (∀ (S : Type) [Fintype S] [DecidableEq S] [AddCommGroup S]
      (f : DihedralReg N → S) (a q w L0 m : ℕ),
      ∃ (stageLaw : Fin (m + 1) → PMF (List (ActualHalfWidthRecord N))),
        stageLaw 0 = actualHalfWidthRecordLaw f w L0 ∧
        (∀ j : Fin m, stageLaw j.succ = (stageLaw j.castSucc).bind (actualLayerCombine a q)) ∧
        stageLaw ⟨m, by omega⟩ =
          (actualHalfWidthRecordLaw f w L0).bind (actualLayeredCombine a q m)) ∧
    (∀ (S : Type) [Fintype S] [DecidableEq S] [AddCommGroup S]
      (f : DihedralReg N → S) (a q w L0 k : ℕ),
      (∃ (evenLaw : Fin (2 * k + 1) → PMF (List (ActualHalfWidthRecord N))),
        evenLaw 0 = actualHalfWidthRecordLaw f w L0 ∧
        (∀ j : Fin (2 * k), evenLaw j.succ = (evenLaw j.castSucc).bind (actualLayerCombine a q)) ∧
        evenLaw ⟨2 * k, by omega⟩ =
          (actualHalfWidthRecordLaw f w L0).bind (actualLayeredCombine a q (2 * k))) ∧
      (∃ (oddLaw : Fin (2 * k + 2) → PMF (List (ActualHalfWidthRecord N))),
        oddLaw 0 = actualHalfWidthRecordLaw f w L0 ∧
        (∀ j : Fin (2 * k + 1), oddLaw j.succ = (oddLaw j.castSucc).bind (actualLayerCombine a q)) ∧
        oddLaw ⟨2 * k + 1, by omega⟩ =
          (actualHalfWidthRecordLaw f w L0).bind (actualLayeredCombine a q (2 * k + 1)))) ∧
    (∀ (a : ℕ) (r₁ r₂ : ActualHalfWidthRecord N), 1 ≤ a →
      combineActualRecords a r₁ r₂ = ⟨r₁.label - r₂.label, (r₁.width + r₂.width) / a⟩ ∧
        a * (combineActualRecords a r₁ r₂).width ≤ r₁.width + r₂.width ∧
        r₁.width + r₂.width < a * ((combineActualRecords a r₁ r₂).width + 1) ∧
        (combineActualRecords a r₁ r₂).width ≤ r₁.width + r₂.width ∧
        (2 ≤ a → 2 * (combineActualRecords a r₁ r₂).width ≤ r₁.width + r₂.width)) ∧
    (∀ (S : Type) [Fintype S] [DecidableEq S] [AddCommGroup S]
      (f : DihedralReg N → S) (s : ZMod N) (a q w L0 m : ℕ), DihedralReflectionHides N f s →
      actualFailureMass f a q w L0 m = 1 - actualIdealHitMass f a q w L0 m ∧
        (0 : ℝ≥0∞) ≤ actualIdealHitMass f a q w L0 m ∧
        actualIdealHitMass f a q w L0 m ≤ 1 ∧
        actualIdealHitMass f a q w L0 0 = ENNReal.ofReal (1 - (1 - 1 / (N : ℝ)) ^ L0) ∧
        actualFailureMass f a q w L0 0 = ENNReal.ofReal ((1 - 1 / (N : ℝ)) ^ L0)) ∧
    (∀ (m : ℕ),
      2 * sieveFreshRecordCount m = sieveRecordCount m ∧
        sieveKeptRecordCount m (sieveFreshRecordCount m) ≤ 2 * sieveFreshRecordCount m) ∧
    (∀ (S : Type) [Fintype S] [DecidableEq S] [AddCommGroup S]
      (f : DihedralReg N → S) (a q w L0 j : ℕ),
      (∀ L ∈ (actualHalfWidthRecordLaw f w L0).support, L.length = L0) ∧
        (∀ L ∈ (actualStageLaw f a q w L0 j).support, 2 ^ j * L.length ≤ L0)) :=
  clause2_endpoint N

/-- **Consumer of the endpoint at a concrete instance.** On the concrete
hiding instance at `N = 4` the endpoint is realised with concrete numbers: the
certified schedule at depth `3` draws `12288` fresh records, keeps at most
`24576` of them across the layers, and the depth-`0` ideal-hit mass of three
fresh records is exactly `37/64` with failure mass `27/64`. -/
example :
    (2 * sieveFreshRecordCount 3 = sieveRecordCount 3 ∧
      sieveFreshRecordCount 3 = 12288 ∧ sieveRecordCount 3 = 24576 ∧
      sieveKeptRecordCount 3 (sieveFreshRecordCount 3) ≤ 2 * sieveFreshRecordCount 3) ∧
    (actualIdealHitMass (S := ZMod 4) concreteOracle 2 2 1 3 0
        = ENNReal.ofReal ((37 : ℝ) / 64) ∧
      actualFailureMass (S := ZMod 4) concreteOracle 2 2 1 3 0
        = ENNReal.ofReal ((27 : ℝ) / 64)) := by
  obtain ⟨_, _, _, hhit, hcount, _⟩ := clause2_endpoint 4
  obtain ⟨hrec, hkept⟩ := hcount 3
  obtain ⟨_, _, _, hhit0, hfail0⟩ := hhit (S := ZMod 4) concreteOracle 0 2 2 1 3 0
    (concreteOracle_hides)
  refine ⟨⟨hrec, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · norm_num [sieveFreshRecordCount, sieveRecordCount]
  · norm_num [sieveKeptRecordCount, sieveFreshRecordCount, sieveRecordCount]
  · rw [hhit0]
    norm_num
  · rw [hfail0]
    norm_num

/-- **The empty branch.** With no fresh record at all the actual run draws
the empty list, the ideal-hit mass is `0` and the failure mass is `1`: the
degenerate end of the same computed law, not a separate constant. -/
example (N : ℕ) [NeZero N] {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (f : DihedralReg N → S) (s : ZMod N) (hf : DihedralReflectionHides N f s)
    (a q w : ℕ) :
    (∀ L ∈ (actualHalfWidthRecordLaw f w 0).support, L.length = 0) ∧
      actualIdealHitMass f a q w 0 0 = ENNReal.ofReal 0 ∧
      actualFailureMass f a q w 0 0 = ENNReal.ofReal 1 := by
  obtain ⟨_, _, _, hhit, _, hlen⟩ := clause2_endpoint N
  obtain ⟨_, _, _, hhit0, hfail0⟩ :=
    hhit (S := S) f s a q w 0 0 hf
  obtain ⟨hfresh, _⟩ := hlen (S := S) f a q w 0 0
  refine ⟨hfresh, ?_, ?_⟩
  · rw [hhit0]
    norm_num
  · rw [hfail0]
    norm_num

/-- **The trivial slope factor.** At the legal slope factor `a = 1` the
child width is the parent width sum itself: the downward rounding is the
identity at `a = 1` and the halving only starts at `a ≥ 2`. -/
example (N : ℕ) [NeZero N] (r₁ r₂ : ActualHalfWidthRecord N) :
    (combineActualRecords 1 r₁ r₂).width = r₁.width + r₂.width ∧
      (combineActualRecords 1 r₁ r₂).label = r₁.label - r₂.label ∧
      2 * (combineActualRecords 2 r₁ r₂).width ≤ r₁.width + r₂.width := by
  obtain ⟨_, _, hwidth, _, _, _⟩ := clause2_endpoint N
  obtain ⟨hline, _, _, _, _⟩ := hwidth 1 r₁ r₂ (by omega)
  obtain ⟨_, _, _, _, hhalf⟩ := hwidth 2 r₁ r₂ (by omega)
  refine ⟨?_, ?_, ?_⟩
  · simp [hline]
  · simp [hline]
  · exact hhalf (by omega)

/-! ### The top-bit coupling of the sieve record process

The flip coupling rests on three facts about the decorated record
process, each consumed here at the general quantifiers and at a concrete
instance. -/

/-- **The low part of a difference.**  The low part of `y - x` in a `2^n`
register is the reduced difference of the low parts of `y` and `x`: the borrow
of the low parts is the only way the two differ.  At a concrete width the
reduced difference is the ordinary difference when the low parts are ordered,
and the wrapped difference otherwise. -/
example : lowPart (n := 4) (9 : ZMod 16) = 1 ∧ lowPart (n := 4) (5 : ZMod 16) = 5 := by
  constructor <;> decide

/-- **The greedy pairing is a matching.**  The two parents of two different
pairs of the greedy window pairing of a list of decorated records without
duplicates are four distinct records: the pairing consumes each record at most
once.  This is the ingredient that makes the ancestries of the children of a
layer pairwise disjoint. -/
example {n R : ℕ} (w t : ℕ) (L : List (DecLabel n R)) (hL : L.Nodup) :
    List.Pairwise (fun p q : DecLabel n R × DecLabel n R =>
      p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)
      (sievePairWith n (fun x : DecLabel n R => x.val) w t L) := by
  exact sievePairWith_matching w t L hL

/-- **The top-bit law of the decorated sieve.**  The top bit of a final label
is the XOR of the fresh top bits feeding it, offset by the skeleton offset, and
the ancestries of two final labels are disjoint: this is the content of the
flip coupling at the level of the record process. -/
example {n m R : ℕ} (hn : 1 ≤ n) (low : Fin R → ZMod (2 ^ (n - 1)))
    (tape : Fin m → List (Fin 2)) (top : Fin R → Fin 2) :
    (∀ x ∈ decSkel low tape top, topBit n x.val = (∑ j ∈ x.sup, top j) + x.off) ∧
      (∀ x ∈ decSkel low tape top, x.sup.Nonempty) ∧
      (∀ x ∈ decSkel low tape top, ∀ y ∈ decSkel low tape top, x ≠ y →
        Disjoint x.sup y.sup) ∧
      ((decSkel low tape top).map (fun x => x.val) = sieveSkeleton n m R low tape top) := by
  have hinv := decSkel_invariant hn low tape top
  have hval := decSkel_values low tape top
  exact ⟨hinv.top_bit, hinv.nonempty, hinv.disjoint_of_mem, hval⟩

/-! ## The top-bit coupling of the sieve record process

The flip coupling is the law that the top bits of the final labels of the
sieve are a disjoint-XOR bundle of the fresh top bits.  The consumer below
exercises it at a concrete instance of the *executable* sieve — the companion of
the well-founded-recursive pairing — and checks the empty and the
degenerate branches of the same program. -/

/-- A concrete low-bit skeleton of four fresh records at register width two:
the first two records share the low bit `0`, the last two the low bit `1`. -/
def couplingLow : Fin 4 → ZMod 2 := fun i => if i.val < 2 then 0 else 1

/-- The coin tape of the single layer: both coins keep their pair. -/
def couplingTape : Fin 1 → List (Fin 2) := fun _ => [1, 1]

/-- **The coupling law holds at the concrete instance.**  The
`TopBitCoupling` is witnessed at register width two, one layer and four fresh
records: the top bits of the final labels are the image of the bundle under
the fresh top bits. -/
example : ∃ O : ℕ, ∃ B : TopBitBundle 4 O,
    ∀ top : Fin 4 → Fin 2,
      (sieveSkeleton 2 1 4 couplingLow couplingTape top).map (topBit 2)
        = List.ofFn (B.apply top) := by
  obtain ⟨O, B, hB⟩ := topBitCoupling 2 1 4 (by decide) couplingLow couplingTape
  exact ⟨O, B, hB⟩

/-- **The executed program keeps the two children of the two window classes.**
The pairing is well-founded recursive and hence not executable; the
executable companion runs the same program. -/
example : (devSkel (n := 2) couplingLow couplingTape (fun _ => (0 : Fin 2))).map
    (fun x => x.val) = [(0 : ZMod 4), (0 : ZMod 4)] := by
  decide

/-- **The fresh top bits reach the final labels through the ancestry.**  With
the fresh top bit of the first record set, the first final label carries it and
the second does not. -/
example : (devSkel (n := 2) couplingLow couplingTape
    (fun i => if i.val = 0 then 1 else 0)).map (fun x => x.val)
      = [(2 : ZMod 4), (0 : ZMod 4)] := by
  decide

/-- **The ancestry of the final labels is the pairing of the fresh records.**
The two children draw on the two disjoint pairs of fresh records, and the
skeleton offset of each of them is the borrow of the low parts of its
parents. -/
example : (devSkel (n := 2) couplingLow couplingTape (fun _ => (0 : Fin 2))).map
      (fun x => (x.sup.card, x.off.val)) = [(2, 0), (2, 0)] := by
  decide

example : (devSkel (n := 2) couplingLow couplingTape (fun _ => (0 : Fin 2))).map
    (fun x => x.sup) = [({0, 1} : Finset (Fin 4)), ({2, 3} : Finset (Fin 4))] := by
  decide

/-- **The top bit of each final label is the XOR of the fresh top bits over
its ancestry, offset by the skeleton offset** — the coupling law, read off the
executed program. -/
example : ∀ (top : Fin 4 → Fin 2),
    (devSkel (n := 2) couplingLow couplingTape top).map (fun x => topBit 2 x.val)
      = (devSkel (n := 2) couplingLow couplingTape top).map
        (fun x => (∑ j ∈ x.sup, top j) + x.off) := by
  intro top
  rw [devSkel_eq]
  refine List.map_congr_left ?_
  intro x hx
  exact (decSkel_invariant (n := 2) (by decide) couplingLow couplingTape top).top_bit x hx

/-- **The empty branch.**  With no fresh record the sieve produces no label at
all. -/
example : (devSkel (n := 2) (R := 0) (fun _ => (0 : ZMod 2)) couplingTape
    (fun _ => (0 : Fin 2))) = [] := by
  decide

/-- **The degenerate branch.**  With no layer the final labels are the fresh
labels themselves, and each of them draws on exactly one fresh top bit. -/
example : (devSkel (n := 2) (m := 0) couplingLow (fun _ => [])
    (fun i => if i.val = 0 then 1 else 0)).map (fun x => x.val)
      = [(2 : ZMod 4), (0 : ZMod 4), (1 : ZMod 4), (1 : ZMod 4)] := by
  decide

example : (devSkel (n := 2) (m := 0) couplingLow (fun _ => [])
    (fun i => if i.val = 0 then 1 else 0)).map (fun x => x.sup.card)
      = [1, 1, 1, 1] := by
  decide

/-- **The recovery endpoint.**  The top-bit coupling of the sieve record process
at every width, depth and number of fresh records; the parity macro ledger of
one stage; and the side conditions of the recovery ledger. -/
example : (∀ n m R : ℕ, TopBitCoupling n m R) ∧
    (∀ w : ℕ, (parityMacroLedger w).1 = 24 * 2 ^ (3 * descentDepth w)) ∧
    (∀ n : ℕ, (recoveryLedger n).samples ≤ (recoveryLedger n).queries) := by
  obtain ⟨h1, _, h3, _, h5⟩ := clause3_endpoint
  refine ⟨h1, ?_, ?_⟩
  · intro w
    exact (h3 w).1
  · intro n
    exact (h5 n).1


/-! ## The Proposition 2.1 reduction of an arbitrary hidden subgroup -/

/-- The hiding oracle of the counter-evidence at `N = 4`: the rotation
part has order `2`, and the two descriptions `H0` (slope `0`) and `H2` (slope
`2`) hide the *same* oracle.  The `SubgroupRecoveryEndpoint` is refuted
here because it asks the program to report the description. -/
example : (H0 : DihedralSubgroupData 4) ≠ H2 ∧ DihedralSubgroupHides f4 H0 ∧
    DihedralSubgroupHides f4 H2 := by
  exact ⟨H0_ne_H2, f4_hides_H0, f4_hides_H2⟩

/-- **The defect is fixed.**  The two distinct descriptions of the same
oracle have the *same* canonical reduced data, and that data is well formed:
the rotation period is `2` and the slope is read modulo `4 / 2 = 2`, so the
slopes `0` and `2` of `H0` and `H2` both reduce to `0`. -/
example : reduceSubgroupData H0 = reduceSubgroupData H2 ∧
    reduceSubgroupData H0 = (⟨2, some 0⟩ : ReducedSubgroupData 4) ∧
    ReducedSubgroupDataWellFormed (reduceSubgroupData H0) := by
  refine ⟨walkGoal_reduced_data_unique f4 H0 H2 f4_hides_H0 f4_hides_H2, ?_,
    walkGoal_reduced_data_well_formed H0⟩
  decide

/-- **The program actually computes the reduced data.**  The reduction
program, run on the concrete oracle `f4` at `N = 4`, reads the rotation period
`2` and the slope residue `0` — the same value the general theorem identifies
with the reduced data. -/
example : subgroupReductionAnswerWith (inferInstance : DecidableEq (ZMod 8)) f4
    = (⟨2, some 0⟩ : ReducedSubgroupData 4) := by
  decide

example : subgroupReductionAnswerWith (inferInstance : DecidableEq (ZMod 8)) f4
    = reduceSubgroupData H0 := by
  exact walkGoal_subgroupReductionAnswer_eq (inferInstance : DecidableEq (ZMod 8)) f4 H0
    f4_hides_H0

/-- **The corrected endpoint at the refutation point.**  At `N = 4` — the
order at which the endpoint is refuted — the reduction program is
zero-error and succeeds with probability one. -/
example : ReducedSubgroupEndpoint 4 (subgroupReductionLedger 4) :=
  walkGoal_reduced_subgroup_endpoint (N := 4)

/-- **The reduction program is zero-error on the concrete instance.** -/
example : (∀ o : Option (ReducedSubgroupData 4),
      o ≠ some (reduceSubgroupData H0) →
        subgroupReductionRunWith (inferInstance : DecidableEq (ZMod 8)) f4 o = 0) ∧
    ENNReal.ofReal 1 ≤
      subgroupReductionRunWith (inferInstance : DecidableEq (ZMod 8)) f4
        (some (reduceSubgroupData H0)) := by
  exact walkGoal_subgroup_reduction_success (inferInstance : DecidableEq (ZMod 8)) f4 H0
    f4_hides_H0

/-- The order-one modulus is a singleton. -/
theorem zmod1_eq (a b : ZMod 1) : a = b := by
  apply ZMod.val_injective
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  omega

/-- A hiding oracle at the degenerate order `N = 1`: the two parities are the
two fibres, and the hidden subgroup is the trivial one (no slope). -/
def subF1 : DihedralReg 1 → ZMod 2 := fun p => if p.2 = true then 1 else 0

/-- The trivial subgroup of `D_1`. -/
def subH1 : DihedralSubgroupData 1 := trivialSubgroup 1

/-- **The degenerate order.**  At `N = 1` the oracle `subF1` hides the
trivial subgroup: the rotations form one fibre, the reflections the other. -/
theorem subF1_hides : DihedralSubgroupHides subF1 subH1 := by
  intro p q
  rcases p with ⟨a, ta⟩
  rcases q with ⟨b, tb⟩
  cases ta <;> cases tb
  · constructor
    · intro _
      refine ⟨0, ?_⟩
      show b = a + ((0 * (1 / 1) : ℕ) : ZMod 1)
      simp [zmod1_eq b a]
    · intro _
      rfl
  · simp [subF1, subH1, trivialSubgroup, DihedralSubgroupOrbit]
  · simp [subF1, subH1, trivialSubgroup, DihedralSubgroupOrbit]
  · constructor
    · intro _
      refine ⟨0, ?_⟩
      show b = a + ((0 * (1 / 1) : ℕ) : ZMod 1)
      simp [zmod1_eq b a]
    · intro _
      rfl

/-- **The empty branch.**  With no reflection in the hidden subgroup the
program finds no reflection partner at the base point and reports no slope. -/
example : subgroupReductionAnswerWith (inferInstance : DecidableEq (ZMod 2)) subF1
    = (⟨1, none⟩ : ReducedSubgroupData 1) := by
  decide

example : reduceSubgroupData subH1 = (⟨1, none⟩ : ReducedSubgroupData 1) := by
  decide

example : subgroupReductionAnswerWith (inferInstance : DecidableEq (ZMod 2)) subF1
    = reduceSubgroupData subH1 := by
  exact walkGoal_subgroupReductionAnswer_eq (inferInstance : DecidableEq (ZMod 2)) subF1 subH1
    subF1_hides

/-- **The corrected endpoint at the degenerate order.** -/
example : ReducedSubgroupEndpoint 1 (subgroupReductionLedger 1) :=
  walkGoal_reduced_subgroup_endpoint (N := 1)

/-- **The general form.**  The corrected endpoint holds at every
positive order, the reduced data of a hidden subgroup is well formed, and the
Proposition 2.1 reduction reads the rotation part and the reflection slope of
the hidden subgroup off the oracle. -/
example : (∀ (N : ℕ) [NeZero N], ReducedSubgroupEndpoint N (subgroupReductionLedger N)) ∧
    (∀ (N : ℕ) [NeZero N] (H : DihedralSubgroupData N),
      ReducedSubgroupDataWellFormed (reduceSubgroupData H)) ∧
    (∀ (N : ℕ) [NeZero N] {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
      (dec : DecidableEq S) (f : DihedralReg N → S) (H : DihedralSubgroupData N)
      (_hf : DihedralSubgroupHides f H),
      subgroupReductionAnswerWith dec f = reduceSubgroupData H) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N instN
    exact walkGoal_reduced_subgroup_endpoint (N := N)
  · intro N instN H
    exact walkGoal_reduced_data_well_formed H
  · intro N instN S instF instDec instAdd dec f H _hf
    exact walkGoal_subgroupReductionAnswer_eq dec f H _hf

/-- **The Proposition 2.1 fibre characterisation.**  Under the hiding
promise the rotation fibre of the base point is the coset of the rotation
subgroup, and the reflection fibre is the coset of the reflection of slope `s`
(modulo the rotation period). -/
example : (∀ (N : ℕ) [NeZero N] {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
      (_dec : DecidableEq S) (f : DihedralReg N → S) (H : DihedralSubgroupData N)
      (_hf : DihedralSubgroupHides f H),
      (∀ a b : ℕ, a < N → b < N →
        (f ((a : ℕ), false) = f ((b : ℕ), false) ↔
          ∃ k : ℕ, ((b : ℕ) : ZMod N) = ((a : ℕ) : ZMod N) +
            ((k * subgroupRotationPeriod H : ℕ) : ZMod N))) ∧
      (∀ a b : ℕ, a < N → b < N →
        (f ((a : ℕ), false) = f ((b : ℕ), true) ↔
          ∃ s : ZMod N, H.slope = some s ∧
            ∃ k : ℕ, ((b : ℕ) : ZMod N) = ((a : ℕ) : ZMod N) + s +
              ((k * subgroupRotationPeriod H : ℕ) : ZMod N)))) := by
  intro N instN S instF instDec instAdd _dec f H _hf
  exact ⟨(walkGoal_prop21_reduction _dec f H _hf).1,
    (walkGoal_prop21_reduction _dec f H _hf).2.1⟩

/-- **The measured cost of the reduction program.**  The program reads the
oracle on `2N + 1` register points and performs `2N` value comparisons; the
ledger carries exactly those accounts with a positive workspace, and
its merge-sort comparison account covers the program's own comparisons. -/
example : subgroupReductionQueryCount 4 = 9 ∧
    subgroupReductionCompareCount 4 = 8 ∧
    (subgroupReductionLedger 4).samples = 9 ∧
    (subgroupReductionLedger 4).queries = 9 ∧
    (subgroupReductionLedger 4).comparisons = sortCompareSteps 9 ∧
    (subgroupReductionLedger 4).integerBits = labelBits 4 ∧
    (subgroupReductionLedger 4).workspaceBits = workspaceBits 5 (labelBits 4) ∧
    0 < (subgroupReductionLedger 4).workspaceBits := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp [subgroupReductionLedger, workspaceBits]

example : (∀ N : ℕ, 1 ≤ N → subgroupReductionCompareCount N
    ≤ sortCompareSteps (subgroupReductionQueryCount N)) := by
  intro N hN
  let : NeZero N := ⟨by omega⟩
  exact walkGoal_subgroup_reduction_compare_budget N


/-! ## The radix objective and the greedy sieve of Algorithm 3 -/

/-- **The radix objective.**  The objective of Algorithm 3 counts the
factors of the radix in a label: `α(0) = 0`, and `α(k)` is the number of
cancelled low base-`r` digits. -/
example : radixAlpha 3 0 = 0 ∧ radixAlpha 3 9 = 2 ∧ radixAlpha 3 6 = 1 ∧
    radixAlpha 3 7 = 0 ∧ radixAlpha 2 12 = 2 := by
  decide

/-- **The objective carries a divisibility.** -/
example : (3 ^ radixAlpha 3 6 : ℕ) ∣ 6 ∧ (3 ^ radixAlpha 3 9 : ℕ) ∣ 9 := by
  decide

/-- **The cancellation step.**  Two labels that agree modulo `r^(a+1)`
give a difference whose objective is at least `a + 1`: this is the progress the
greedy pairing of Algorithm 3 buys. -/
example : radixAlpha 3 (9 - 3) = 1 ∧ radixAlpha 3 6 = 1 := by
  decide

example : radixAlpha 3 (9 - 3) ≥ 0 + 1 := by
  have h := radixAlpha_cancellation 3 9 3 0 (by decide) (by decide) (by decide)
  omega

/-- **The final labels.**  A label below `N = r^n` whose low `n - 1`
base-`r` digits are cancelled is a multiple of `N / r` with a coefficient
below `r`. -/
example : ∀ (_hr : 2 ≤ 3) (_hn : 1 ≤ 2) (_hk : 3 < 3 ^ 2) (_h : 3 ^ (2 - 1) ∣ 3),
    ∃ b : ℕ, b < 3 ∧ 3 = b * 3 ^ (2 - 1) := by
  intro _hr _hn _hk _h
  exact radixFinalLabel 3 2 3 _hr _hn _hk _h

/-- **The greedy sieve.**  The greedy pairing of Algorithm 3 attains the
best pairing value over the α-minimising sublist. -/
example : radixMinAlpha 3 [1, 2, 4, 5, 7, 8] = 0 ∧
    radixGreedyValue 3 9 [1, 2, 4, 5, 7, 8] = 1 := by
  decide

/-- **The progress of the greedy sieve.**  Two labels of the α-minimising
sublist that agree modulo `r^(a+1)` force the greedy pairing to cancel one more
base-`r` digit. -/
example : radixGreedyValue 3 9 [1, 2, 4, 5, 7, 8] ≥
    radixMinAlpha 3 [1, 2, 4, 5, 7, 8] + 1 := by
  have h := radixGreedy_progress 3 9 (by decide) [1, 2, 4, 5, 7, 8] 5 2 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  omega

/-- **The greedy value dominates every pair of the sublist.** -/
example : radixPairValue 3 9 1 2 = 1 ∧ radixPairValue 3 9 1 8 = 0 ∧
    radixGreedyValue 3 9 [1, 2, 4, 5, 7, 8] ≥ radixPairValue 3 9 1 2 := by
  refine ⟨by decide, by decide, ?_⟩
  have h := radixGreedyValue_ge 3 9 [1, 2, 4, 5, 7, 8] 1 2 (by decide)
  omega

/-! ## The potential function of Theorem 5.1

The radix greedy sieve of Algorithm 3 is measured by the value
`V(k) = 3^{-√(2(n-1-α(k)))}` of Theorem 5.1's proof.  The clauses below
consume the value function, the paper's equation (4) on the expected value of
the extracted child, the positivity of the expected change, the initial-value
bound and the ledger of the radix budget. -/

/-- **The value function of Theorem 5.1.**  The value of a label never
exceeds one, and it is exactly one when the label has no uncancelled trit
left; the final states of Algorithm 3 step 3 (the labels with `N/r ∣ k`) are
exactly the labels of value one. -/
example : ∀ (r n k : ℕ) (_hr : 2 ≤ r) (_hn : 1 ≤ n) (_hk : k < r ^ n),
    radixValue r n k ≤ 1 ∧
      (radixValue r n k = 1 ↔ radixBeta r n k = 0) ∧
      (k ≠ 0 → (radixValue r n k = 1 ↔ radixFinalTest r n k)) := by
  intro r n k _ _ hk
  refine ⟨radixValue_le_one r n k, radixValue_eq_one_iff r n k, ?_⟩
  intro hk0
  exact radixFinalValue r n k (by omega) (by omega) hk hk0

/-- **The value at concrete labels.**  At `N = 3^2` the labels `3` and
`6` are final states of value one, while the zero label is worth less than
one (the paper's convention `α(0) = 0` makes it worthless). -/
example : radixValue 3 2 3 = 1 ∧ radixValue 3 2 6 = 1 ∧ radixValue 3 2 0 < 1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold radixValue
    rw [show radixBeta 3 2 3 = 0 by rfl]
    simp
  · unfold radixValue
    rw [show radixBeta 3 2 6 = 0 by rfl]
    simp
  · have hne : radixValue 3 2 0 ≠ 1 := by
      intro hh
      have hz := (radixValue_eq_one_iff 3 2 0).mp hh
      have h1 : radixBeta 3 2 0 = 1 := by rfl
      omega
    have hle := radixValue_le_one 3 2 0
    exact lt_of_le_of_ne hle hne

/-- **The paper's equation (4) for every pair of the α-minimising
sublist.**  The expected value of the extracted child is at least the mean of
the value of a parent and the value of a child with `m` more cancelled trits. -/
example : ∀ (r n k ℓ : ℕ) (_hr : 2 ≤ r) (_hn : 1 ≤ n) (_hk : k < r ^ n) (_hℓ : ℓ < r ^ n)
    (_hne : k ≠ ℓ) (_hα : radixAlpha r k = radixAlpha r ℓ) (_hsum : k + ℓ ≠ r ^ n)
    (_hradix : r ^ radixAlpha r k ∣ radixDiff k ℓ),
    radixExpectedChildValue r n k ℓ ≥
      (radixValue r n k
        + Real.exp (-(Real.log 3) * Real.sqrt (2 * ((radixBeta r n k - radixSharedTrits r k ℓ : ℕ) : ℝ))))
        / 2 := by
  intro r n k ℓ _hr _hn _hk _hℓ _hne _hα _hsum _hradix
  exact radixExpectedChildValue_lower r n k ℓ (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)

/-- **Equation (4) at a concrete instance.**  At `N = 27` the labels `3`
and `12` of the α-minimising sublist share one trit; the extracted child `18`
has two cancelled trits and is worth one, so the expected value of the child
is exactly the paper's bound. -/
example : radixSharedTrits 3 3 12 = 1 ∧ radixBeta 3 3 3 = 1 ∧
    radixExpectedChildValue 3 3 3 12 = (radixValue 3 3 3 + 1) / 2 := by
  have hshare : radixSharedTrits 3 3 12 = 1 := by decide
  have hβ : radixBeta 3 3 3 = 1 := by decide
  have h15 : radixBeta 3 3 15 = 1 := by decide
  have h18 : radixBeta 3 3 18 = 0 := by decide
  have hval : radixExpectedChildValue 3 3 3 12 = (radixValue 3 3 3 + 1) / 2 := by
    have hmod1 : (3 + 12) % 3 ^ 3 = 15 := by decide
    have hmod2 : (3 + 3 ^ 3 - 12) % 3 ^ 3 = 18 := by decide
    unfold radixExpectedChildValue
    rw [hmod1, hmod2]
    unfold radixValue
    rw [h15, h18, hβ]
    norm_num [Real.sqrt_mul, Real.sqrt_zero, Real.exp_zero]
  exact ⟨hshare, hβ, hval⟩

/-- **The positivity of the expected change for every pair.**  When the
parents share more than `√(2β)` trits, the expected value of the extracted
child is more than the total value of the two parents: the sieve makes
progress. -/
example : ∀ (r n k ℓ : ℕ) (_hr : 2 ≤ r) (_hn : 1 ≤ n) (_hk : k < r ^ n) (_hℓ : ℓ < r ^ n)
    (_hne : k ≠ ℓ) (_hα : radixAlpha r k = radixAlpha r ℓ) (_hsum : k + ℓ ≠ r ^ n)
    (_hradix : r ^ radixAlpha r k ∣ radixDiff k ℓ)
    (_hm : Real.sqrt (2 * (radixBeta r n k : ℝ)) < radixSharedTrits r k ℓ),
    radixExpectedChildValue r n k ℓ > 2 * radixValue r n k := by
  intro r n k ℓ _hr _hn _hk _hℓ _hne _hα _hsum _hradix _hm
  exact radixExpectedChildValue_gt r n k ℓ (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) _hm

/-- **The positivity at a concrete instance.**  At `N = 81` the labels
`1` and `28` share three trits, more than `√(2β) = √6`; the extracted child
`54` is a final state of value one. -/
example : radixSharedTrits 3 1 28 = 3 ∧ radixBeta 3 4 1 = 3 ∧
    radixAlpha 3 54 = 3 ∧ radixExpectedChildValue 3 4 1 28 > 2 * radixValue 3 4 1 := by
  have hshare : radixSharedTrits 3 1 28 = 3 := by decide
  have hβ : radixBeta 3 4 1 = 3 := by decide
  have hα : radixAlpha 3 54 = 3 := by decide
  have hpos : radixExpectedChildValue 3 4 1 28 > 2 * radixValue 3 4 1 := by
    have hsq : Real.sqrt (2 * (radixBeta 3 4 1 : ℝ)) < radixSharedTrits 3 1 28 := by
      rw [hβ, hshare]
      have hlt : (6:ℝ) < 9 := by norm_num
      have hsq' : Real.sqrt 6 < 3 :=
        (Real.sqrt_lt' (by norm_num : (0:ℝ) < 3) : Real.sqrt 6 < 3 ↔ (6:ℝ) < 3 ^ 2).mpr (by norm_num)
      norm_num at hsq' ⊢
      exact hsq'
    have h := radixExpectedChildValue_gt 3 4 1 28 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hsq
    exact h
  exact ⟨hshare, hβ, hα, hpos⟩

/-- **The initial value of the sieve.**  A list of fresh labels is worth
at least `|L| · 3^{-√(2(n-1))}`: this is the input of the paper's `V(L) ≥ C·n`. -/
example : ∀ (r n : ℕ) (_hr : 2 ≤ r) (_hn : 1 ≤ n) (L : List ℕ) (_hL : ∀ k ∈ L, k < r ^ n),
    (L.length : ℝ) * Real.exp (-(Real.log 3) * Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)))
      ≤ radixListValue r n L := by
  intro r n _hr _hn L _hL
  exact radixListValue_ge r n (by omega) (by omega) L _hL

/-- **The initial value at a concrete instance.**  The three labels
`0, 3, 6` of `N = 9` are worth the sum of their values, and the list is
worth at least three times the value of the zero label. -/
example : radixListValue 3 2 [0, 3, 6] = radixValue 3 2 0 + radixValue 3 2 3 + radixValue 3 2 6 ∧
    3 * Real.exp (-(Real.log 3) * Real.sqrt (2 * ((2 - 1 : ℕ) : ℝ))) ≤ radixListValue 3 2 [0, 3, 6] := by
  refine ⟨?_, ?_⟩
  · have hsum : radixListValue 3 2 [0, 3, 6]
        = radixValue 3 2 0 + (radixValue 3 2 3 + (radixValue 3 2 6 + 0)) := by
      simp only [radixListValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [hsum]
    ring
  · have h := radixListValue_ge 3 2 (by decide) (by decide) [0, 3, 6] (by decide)
    have hlen : ((List.length [0, 3, 6] : ℕ) : ℝ) = 3 := by norm_num
    rw [hlen] at h
    exact h

/-- **The ledger of the radix budget.**  The ledger's sampling
count does not exceed its query count, its comparison and bit accounts cover
the sorting shapes, it reserves a positive workspace, and its
query count fits the query shape `3^{√(2n)}·(n+1)` declared by
`RadixRecoveryEndpoint`. -/
example : ∀ (r n : ℕ) (_hn : 1 ≤ n),
    (radixBudgetLedger r n).samples ≤ (radixBudgetLedger r n).queries ∧
      sortCompareSteps (radixBudgetLedger r n).samples ≤ (radixBudgetLedger r n).comparisons ∧
      sortBitOps (radixBudgetLedger r n).samples (radixBudgetLedger r n).integerBits
        ≤ (radixBudgetLedger r n).bitOps ∧
      0 < (radixBudgetLedger r n).workspaceBits ∧
      ((radixBudgetLedger r n).queries : ℝ) ≤ 3 ^ Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) + 1) := by
  intro r n hn
  exact ⟨radixBudgetLedger_samples_le_queries r n, radixBudgetLedger_comparisons r n,
    radixBudgetLedger_bitOps r n, radixBudgetLedger_workspace r n hn,
    radixBudgetLedger_queries_le r n hn⟩


/-! ### The pigeonhole principle and the per-period attrition of Theorem 5.1 -/

/-- **The pigeonhole principle at full generality.**  A list of distinct
labels below `N = r^n` with a common objective `a` that pairwise disagree up
to sign modulo `r^(a+m+1)` has at most `(r/2)·r^m` members: the paper's
counting of the digit patterns of the α-minimising sublist. -/
example : ∀ (r n a m : ℕ) (_hr : 3 ≤ r) (_hn : 1 ≤ n) (L : List ℕ)
    (_hbound : ∀ k ∈ L, k < r ^ n) (_halpha : ∀ k ∈ L, radixAlpha r k = a)
    (_hnonzero : ∀ k ∈ L, k ≠ 0) (_hnodup : L.Nodup)
    (_hsep : ∀ k ∈ L, ∀ ℓ ∈ L, k ≠ ℓ → ¬ radixSignAgree (r ^ (a + m + 1)) k ℓ),
    L.length ≤ (r / 2) * r ^ m := by
  intro r n a m hr hn L hbound halpha hnonzero hnodup hsep
  exact radixPigeonhole hr hn hbound halpha hnonzero hnodup hsep

/-- **The paper's count for `r = 3`.**  The same statement in the paper's
base reads `|L'| ≤ 3^m`. -/
example : ∀ (n a m : ℕ) (_hn : 1 ≤ n) (L : List ℕ)
    (_hbound : ∀ k ∈ L, k < 3 ^ n) (_halpha : ∀ k ∈ L, radixAlpha 3 k = a)
    (_hnonzero : ∀ k ∈ L, k ≠ 0) (_hnodup : L.Nodup)
    (_hsep : ∀ k ∈ L, ∀ ℓ ∈ L, k ≠ ℓ → ¬ radixSignAgree (3 ^ (a + m + 1)) k ℓ),
    L.length ≤ 3 ^ m := by
  intro n a m hn L hbound halpha hnonzero hnodup hsep
  exact radixPigeonhole_three hn hbound halpha hnonzero hnodup hsep

/-- **The sign-normalised digit pattern detects agreement up to sign.**
The labels `1` and `26` of `N = 27` are the same state up to sign, and their
sign-normalised digit patterns agree at the level `m = 2`. -/
example : radixPatternIndex 3 0 1 2 = radixPatternIndex 3 0 26 2 ∧
    radixSignAgree (3 ^ (0 + 2 + 1)) 1 26 := by
  have hpat : radixPatternIndex 3 0 1 2 = radixPatternIndex 3 0 26 2 := by decide
  refine ⟨hpat, ?_⟩
  exact radixPatternIndex_agrees (r := 3) (a := 0) (k := 1) (ℓ := 26) (m := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) hpat

/-- **The greedy pairing value dominates every pair of the sublist.**
The greedy sieve of Algorithm 3 picks the *best* pair of the α-minimising
sublist, and the paper's pigeonhole argument needs exactly that reading. -/
example : ∀ (r N : ℕ) (L : List ℕ) (k ℓ : ℕ)
    (_hk : k ∈ radixMinAlphaSublist r L) (_hℓ : ℓ ∈ radixMinAlphaSublist r L)
    (_hne : k ≠ ℓ),
    radixPairValue r N k ℓ ≤ radixGreedyValue r N L := by
  intro r N L k ℓ hk hℓ hne
  exact radixGreedyValue_ge_pair hk hℓ hne

/-- **The greedy bound separates the labels.**  A pair whose child has
objective at most `a + m` does not agree up to sign modulo `r^(a+m+1)`. -/
example : ∀ (r n a m k ℓ : ℕ) (_hr : 2 ≤ r) (_hn : 1 ≤ n)
    (_hk : k < r ^ n) (_hℓ : ℓ < r ^ n) (_hne : k ≠ ℓ)
    (_hα : radixAlpha r k = a) (_hαℓ : radixAlpha r ℓ = a)
    (_hsum : k + ℓ ≠ r ^ n) (_ham : a + m + 1 ≤ n)
    (_hpv : radixPairValue r (r ^ n) k ℓ ≤ a + m),
    ¬ radixSignAgree (r ^ (a + m + 1)) k ℓ := by
  intro r n a m k ℓ hr hn hk hℓ hne hα hαℓ hsum ham hpv
  exact radixPairValue_le_separates hr hn hk hℓ hne hα hαℓ hsum ham hpv

/-- **The α-minimising sublist is a packing of digit patterns.**  Under
the greedy bound of Algorithm 3 the sublist has at most `3^m` members. -/
example : ∀ (n m : ℕ) (_hn : 1 ≤ n) (L : List ℕ)
    (_hbound : ∀ k ∈ L, k < 3 ^ n) (_hnonzero : ∀ k ∈ L, k ≠ 0) (_hnodup : L.Nodup)
    (_hstates : ∀ k ∈ L, ∀ ℓ ∈ L, k ≠ ℓ → k + ℓ ≠ 3 ^ n)
    (_ham : radixMinAlpha 3 L + m + 1 ≤ n)
    (_hgreedy : radixGreedyValue 3 (3 ^ n) L ≤ radixMinAlpha 3 L + m),
    (radixMinAlphaSublist 3 L).length ≤ 3 ^ m := by
  intro n m hn L hbound hnonzero hnodup hstates ham hgreedy
  exact radixMinAlphaSublist_length_le_three hn hbound hnonzero hnodup hstates ham hgreedy

/-- **The per-period attrition at full generality.**  Over one period of
the radix sieve the expected loss of the value `V(L)` is at most the paper's
`C = 1`. -/
example : ∀ (n m : ℕ) (_hn : 1 ≤ n) (L : List ℕ)
    (_hbound : ∀ k ∈ L, k < 3 ^ n) (_hnonzero : ∀ k ∈ L, k ≠ 0) (_hnodup : L.Nodup)
    (_hstates : ∀ k ∈ L, ∀ ℓ ∈ L, k ≠ ℓ → k + ℓ ≠ 3 ^ n)
    (_ham : radixMinAlpha 3 L + m + 1 ≤ n)
    (_hgreedy : radixGreedyValue 3 (3 ^ n) L ≤ radixMinAlpha 3 L + m)
    (_hm : (m : ℝ) ≤ Real.sqrt (2 * ((n - 1 - radixMinAlpha 3 L : ℕ) : ℝ))),
    radixPeriodAttrition 3 n (radixMinAlphaSublist 3 L) ≤ 1 := by
  intro n m hn L hbound hnonzero hnodup hstates ham hgreedy hm
  exact radixPeriodAttrition_le_one hn hbound hnonzero hnodup hstates ham hgreedy hm

/-- **The pigeonhole bound at a tight concrete instance.**  At `N = 27`
the nine distinct states of objective `α = 0` exhaust the paper's count
`|L'| ≤ 3^m = 3^2`: the α-minimising sublist has exactly nine members and the
greedy value of Algorithm 3 is `2 = α + m`. -/
example : (radixMinAlphaSublist 3 [1, 2, 4, 5, 7, 8, 10, 11, 13]).length = 9 ∧
    radixGreedyValue 3 27 [1, 2, 4, 5, 7, 8, 10, 11, 13] = 2 ∧
    radixMinAlpha 3 [1, 2, 4, 5, 7, 8, 10, 11, 13] = 0 ∧
    (radixMinAlphaSublist 3 [1, 2, 4, 5, 7, 8, 10, 11, 13]).length ≤ 3 ^ 2 := by
  have hlen : (radixMinAlphaSublist 3 [1, 2, 4, 5, 7, 8, 10, 11, 13]).length = 9 := by
    decide
  have hgreedy : radixGreedyValue 3 27 [1, 2, 4, 5, 7, 8, 10, 11, 13] = 2 := by
    decide
  have hmin : radixMinAlpha 3 [1, 2, 4, 5, 7, 8, 10, 11, 13] = 0 := by
    decide
  have hbound : ∀ k ∈ ([1, 2, 4, 5, 7, 8, 10, 11, 13] : List ℕ), k < 3 ^ 3 := by
    decide
  have hnonzero : ∀ k ∈ ([1, 2, 4, 5, 7, 8, 10, 11, 13] : List ℕ), k ≠ 0 := by
    decide
  have hnodup : ([1, 2, 4, 5, 7, 8, 10, 11, 13] : List ℕ).Nodup := by
    decide
  have hstates : ∀ k ∈ ([1, 2, 4, 5, 7, 8, 10, 11, 13] : List ℕ),
      ∀ ℓ ∈ ([1, 2, 4, 5, 7, 8, 10, 11, 13] : List ℕ), k ≠ ℓ → k + ℓ ≠ 3 ^ 3 := by
    decide
  have h27 : (3 : ℕ) ^ 3 = 27 := by decide
  have hpack := radixMinAlphaSublist_length_le_three (n := 3) (m := 2)
    (L := [1, 2, 4, 5, 7, 8, 10, 11, 13]) (by decide) hbound hnonzero hnodup hstates
    (by rw [hmin]) (by rw [hmin, h27, hgreedy])
  refine ⟨hlen, hgreedy, hmin, ?_⟩
  exact hpack

/-- **The per-period attrition at a tight concrete instance.**  The period
of the sieve that exhausts the nine states of objective `α = 0` at `N = 27`
destroys at most the paper's `C = 1`. -/
example : radixPeriodAttrition 3 3 (radixMinAlphaSublist 3 [1, 2, 4, 5, 7, 8, 10, 11, 13]) ≤ 1 := by
  have hmin : radixMinAlpha 3 [1, 2, 4, 5, 7, 8, 10, 11, 13] = 0 := by
    decide
  have hgreedy : radixGreedyValue 3 27 [1, 2, 4, 5, 7, 8, 10, 11, 13] = 2 := by
    decide
  have h27 : (3 : ℕ) ^ 3 = 27 := by decide
  have hm : (2 : ℝ) ≤ Real.sqrt (2 * ((3 - 1 - radixMinAlpha 3 [1, 2, 4, 5, 7, 8, 10, 11, 13] : ℕ) : ℝ)) := by
    rw [hmin]
    norm_num
  have h := radixPeriodAttrition_le_one (n := 3) (m := 2)
    (L := [1, 2, 4, 5, 7, 8, 10, 11, 13]) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rw [hmin]) (by rw [hmin, h27, hgreedy]) hm
  exact h


/-! ### The read-out of `s mod r` (Algorithm 3, step 3) -/

/-- **The read-out of `s mod r` at full generality.**  A final label of the
radix sieve reads out a non-zero component of the hidden shift, and the two
signs of the same state read out opposite components. -/
example : ∀ (r n k : ℕ) (_hr : 2 ≤ r) (_hn : 1 ≤ n) (_hk : 0 < k) (_hk' : k < r ^ n)
    (_hdiv : r ^ (n - 1) ∣ k),
    1 ≤ radixShiftReadout r n k ∧ radixShiftReadout r n k < r ∧
      radixShiftReadout r n (r ^ n - k) + radixShiftReadout r n k = r := by
  intro r n k hr hn hk hk' hdiv
  refine ⟨(radixShiftReadout_pos hr hn hk hk' hdiv).1, (radixShiftReadout_pos hr hn hk hk' hdiv).2, ?_⟩
  exact radixShiftReadout_sign hr hn hk hk' hdiv

/-- **The read-out at a concrete instance.**  At `N = 27` the final
labels `9` and `18` are the two signs of the same state, and they read out the
opposite components `1` and `2` of `s mod 3`. -/
example : radixShiftReadout 3 3 9 = 1 ∧ radixShiftReadout 3 3 18 = 2 ∧
    radixShiftReadout 3 3 (3 ^ 3 - 18) + radixShiftReadout 3 3 18 = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · exact radixShiftReadout_sign (r := 3) (n := 3) (k := 18)
      (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### The periods of the radix sieve and the total bound of §4 -/

/-- **The period transition at a concrete instance.**  At `N = 27` the
α-minimising sublist of the nine fresh records is the whole list — every
record is coprime to `3`, so every objective is `0` — and the greedy pairing
extracts the child `9`, which is a final state of the sieve. -/
example : radixKeptLabels 3 [1, 2, 4, 5, 7, 8, 10, 11, 13] = [] ∧
    radixPeriodChildren 3 27 [1, 2, 4, 5, 7, 8, 10, 11, 13] = [9] ∧
    radixPeriodStep 3 27 [1, 2, 4, 5, 7, 8, 10, 11, 13] = [9] := by
  decide

/-- **The degenerate branches of the same program.**  The empty list and
the single-label list have no greedy pair, so the period consumes the
α-minimising sublist and extracts nothing. -/
example : radixPeriodChildren 3 27 [] = [] ∧ radixPeriodStep 3 27 [] = [] ∧
    radixPeriodChildren 3 27 [9] = [] ∧ radixPeriodStep 3 27 [9] = [] := by
  decide

/-- **The run of the same program at the concrete instance.**  One period
leaves the final state `9`; the next period has nothing left to extract, and
the run is over. -/
example : radixSieveRun 3 27 1 [1, 2, 4, 5, 7, 8, 10, 11, 13] = [9] ∧
    radixSieveRun 3 27 2 [1, 2, 4, 5, 7, 8, 10, 11, 13] = [] := by
  decide

/-- **The value account of one period at a concrete instance.**  The
period destroys at most the value of the α-minimising sublist it consumes. -/
example : radixListValue 3 3 [1, 2, 4, 5, 7, 8, 10, 11, 13]
      - radixPeriodAttrition 3 3 (radixMinAlphaSublist 3 [1, 2, 4, 5, 7, 8, 10, 11, 13])
    ≤ radixListValue 3 3 (radixPeriodStep 3 27 [1, 2, 4, 5, 7, 8, 10, 11, 13]) := by
  exact radixListValue_step_lower 3 3 27 [1, 2, 4, 5, 7, 8, 10, 11, 13]

/-- **The progress of one period at a concrete instance.**  The greedy
pair `(4, 5)` cancels two trits, so the period leaves a list whose minimal
objective is strictly larger. -/
example : radixMinAlpha 3 (radixPeriodStep 3 27 [1, 2, 4, 5, 7, 8, 10, 11, 13])
    ≥ radixMinAlpha 3 [1, 2, 4, 5, 7, 8, 10, 11, 13] + 1 := by
  refine radixPeriodStep_minAlpha ?_
  have h : radixGreedyPair 3 27 [1, 2, 4, 5, 7, 8, 10, 11, 13] = some (1, 8) := by decide
  refine ⟨1, 8, h, ?_⟩
  have hv : radixPairValue 3 27 1 8 = 2 := by decide
  have hm : radixMinAlpha 3 [1, 2, 4, 5, 7, 8, 10, 11, 13] = 0 := by decide
  rw [hv, hm]
  norm_num

/-- **The minimal objective of a list is the minimum over its labels.**
The α-minimising sublist of the sieve is the set of the labels of minimal
objective — the property the period transition of the paper relies on. -/
example : ∀ (r : ℕ) (L : List ℕ) (k : ℕ), k ∈ L →
    radixMinAlpha r L ≤ radixAlpha r k := by
  intro r L k hk
  exact radixMinAlpha_le r L k hk

/-- **The value of the run at full generality.**  Over `p` periods the
sieve destroys at most `p` of value — the paper's `C = 1` per period. -/
example : ∀ (n p : ℕ) (_hn : 1 ≤ n) {L : List ℕ}
    (_hp : ∀ q, q < p → RadixPeriodConditions n (radixSieveRun 3 (3 ^ n) q L)),
    radixListValue 3 n (radixSieveRun 3 (3 ^ n) p L) ≥ radixListValue 3 n L - (p : ℝ) := by
  intro n p hn L hp
  exact radixSieve_value_lower n p hn hp

/-- **The progress of the run at full generality.**  Each period cancels
one more trit, so after `p` periods the minimal objective has risen by `p`. -/
example : ∀ (n p : ℕ) (_hn : 1 ≤ n) {L : List ℕ}
    (_hp : ∀ q, q < p → RadixPeriodConditions n (radixSieveRun 3 (3 ^ n) q L)),
    radixMinAlpha 3 (radixSieveRun 3 (3 ^ n) p L) ≥ radixMinAlpha 3 L + p := by
  intro n p hn L hp
  exact radixSieveRun_minAlpha n p hn hp

/-- **The total bound of §4 in the form the argument actually uses.**
The hypothesis on the initial list is the *value* bound `V(L) ≥ C·n` of §4
with `C = 1`; the particular length of the paper's initial list is only one
way to obtain it. -/
example : ∀ (n p : ℕ) (_hn : 1 ≤ n) {L : List ℕ}
    (_hL : ∀ k ∈ L, k < 3 ^ n) (_hinit : (n : ℝ) ≤ radixListValue 3 n L)
    (_hp : ∀ q, q < p → RadixPeriodConditions n (radixSieveRun 3 (3 ^ n) q L))
    (_hfinal : ∀ k ∈ radixSieveRun 3 (3 ^ n) p L, radixFinalTest 3 n k),
    1 ≤ (radixSieveRun 3 (3 ^ n) p L).length := by
  intro n p hn L hL hinit hp hfinal
  exact radixSieve_final_states_of_value n p hn hL hinit hp hfinal

/-- **The total bound of §4 at full generality.**  A run of the radix
sieve whose periods satisfy the paper's own conditions and whose surviving
list consists of final states ends with at least one final state.  The
hypotheses are the paper's: fresh labels, the packing bound of the
α-minimising sublist, the sign identification, a productive greedy pairing,
and a surviving list of final states.  No success certificate and no fairness
assumption is an input. -/
example : ∀ (n p : ℕ) (_hn : 1 ≤ n) {L : List ℕ}
    (_hL : ∀ k ∈ L, k < 3 ^ n) (_hlen : L.length = radixFreshRecords n)
    (_hp : ∀ q, q < p → RadixPeriodConditions n (radixSieveRun 3 (3 ^ n) q L))
    (_hfinal : ∀ k ∈ radixSieveRun 3 (3 ^ n) p L, radixFinalTest 3 n k),
    1 ≤ (radixSieveRun 3 (3 ^ n) p L).length := by
  intro n p hn L hL hlen hp hfinal
  exact radixSieve_final_states n p hn hL hlen hp hfinal

/-! ## The `s mod r` read-out of the final states (Algorithm 3, step 3) -/

/-- **The read-out of the final state at full generality.**  For a final
index `a` that is a unit modulo `r`, the read-out program of the state
tomography returns the hidden shift modulo `r`. -/
example : ∀ (r n : ℕ) [NeZero r] (_hr : 2 ≤ r) (s : ℕ) (a : ℕ)
    (_hunit : IsUnit (a : ZMod r)),
    radixReadout r a (radixPhaseIndex r n s (radixFinalStateLabel r n a))
      = (s % r : ZMod r) := by
  intro r n instR hr s a hunit
  exact radixReadout_correct r n hr s a hunit

/-- **The actual phase of the final state at full generality.**  The phase
of the *real* dihedral record at the final label `a·N/r` is the `r`-th root of
unity of index `s·a mod r`: the state tomography of Algorithm 3 step 3 reads
that root off the record the sieve actually produces. -/
example : ∀ (r n : ℕ) [NeZero r] (_hr : 2 ≤ r) (_hn : 1 ≤ n) (s : ZMod (r ^ n))
    (a : ℕ) (_ha : a < r),
    dihedralQubitPhase (r ^ n) s ((radixFinalStateLabel r n a : ℕ) : ZMod (r ^ n))
      = radixRootOfUnity r ((s.val * a) % r) := by
  intro r n instR hr hn s a ha
  exact radixFinalPhase r n hr hn s a ha

/-- **The phase index of a final label at full generality.**  The state
tomography reads the index `s·a mod r` of the hidden shift at the final state
of index `a`. -/
example : ∀ (r n s a : ℕ) (_hr : 2 ≤ r),
    radixPhaseIndex r n s (radixFinalStateLabel r n a) = (s * a) % r := by
  intro r n s a hr
  exact radixPhaseIndex_final r n s a hr

/-- **The read-out of a terminal label of the run at full generality.**
A terminal label of the radix sieve run — a label with `N/r ∣ k` below the
order `N = 3^n` — is the label of a final state; its index is a unit modulo
`3`, and the read-out of the program at that label returns the hidden shift
modulo `3`. -/
example : ∀ (n : ℕ) (_hn : 1 ≤ n) (s : ZMod (3 ^ n)) (k : ℕ)
    (_hk : radixFinalTest 3 n k) (_hklt : k < 3 ^ n),
    ∃ a : ℕ, 0 < a ∧ a < 3 ∧ k = radixFinalStateLabel 3 n a ∧
      radixFinalIndex 3 n k = a ∧
      radixReadout 3 a (radixPhaseIndex 3 n s.val k) = ((s.val % 3 : ℕ) : ZMod 3) := by
  intro n hn s k hk hklt
  exact radixRunTerminalReadout 3 n (by omega) hn (by norm_num) s k hk hklt

/-- **The read-out at a concrete instance.**  At `N = 27` with the hidden
shift `s = 5` the two final labels `9` and `18` are the two signs of the same
state; the tomography reads the phase indices `2` and `1`, and the read-out
program returns the hidden shift `5 mod 3 = 2` from either of them. -/
example : radixFinalStateLabel 3 3 1 = 9 ∧ radixFinalStateLabel 3 3 2 = 18 ∧
    radixPhaseIndex 3 3 5 9 = 2 ∧ radixPhaseIndex 3 3 5 18 = 1 ∧
    radixReadout 3 1 2 = 2 ∧ radixReadout 3 2 1 = 2 ∧
    (5 % 3 : ZMod 3) = 2 := by
  decide +kernel

/-- **The candidate set of the read-out at a concrete instance.**  The
read-out of the final state of index `1` with phase index `2` and the read-out
of the final state of index `2` with phase index `1` are both consistent with
exactly the hidden shift `2`. -/
example : radixShiftCandidates 3 1 2 = {2} ∧ radixShiftCandidates 3 2 1 = {2} := by
  decide

/-- **The degenerate branch of the read-out.**  A final index that is not
a unit carries no information: for the zero index the candidate set is the
whole of `ZMod r` at a zero phase index and empty otherwise, and the read-out
decision is `0`. -/
example : radixShiftCandidates 3 0 0 = Finset.univ ∧ radixShiftCandidates 3 0 1 = ∅ ∧
    radixReadout 3 0 1 = 0 := by
  decide +kernel

/-- **The actual label law of the record experiment.**  The fresh records
the radix sieve draws from carry uniform labels: the label component of the
actual record law has mass `1/N` at every label. -/
example : ∀ (N : ℕ) [NeZero N] {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (f : DihedralReg N → S) (_s : ZMod N), DihedralReflectionHides N f _s →
    ∀ k : ZMod N, radixActualLabelLaw f k = ENNReal.ofReal (1 / (N : ℝ)) := by
  intro N instN S instF instDec instAdd f s hf k
  exact Qatlib.Concepts.HspRecovery.OpenSieve.clause2_actual_label_mass f s hf k

/-- **The terminal labels of the actual run.**  The law of the labels the
radix sieve produces from the actual fresh records of the record experiment is
the image of the actual label law under the sieve run. -/
example : ∀ (N : ℕ) [NeZero N] {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (f : DihedralReg N → S) (r i p : ℕ),
    (radixSieveTerminalLabels f r i p).support
      = radixSieveRun r N p '' (radixActualLabels f i).support := by
  intro N instN S instF instDec instAdd f r i p
  rw [radixSieveTerminalLabels, PMF.support_map]

/-! ## The level-by-level read-out of the radix recursion -/

/-- **The recursion determines the hidden shift at full generality.**  The
`n` level read-outs of the radix recursion — each of them an Algorithm 3
read-out at a sub-order — reassemble to the hidden shift. -/
example : ∀ (r n : ℕ) [NeZero r] (_hr : 2 ≤ r) (s : ℕ) (_hs : s < r ^ n),
    radixReadoutValue r (radixReadouts r n s) = s ∧
      (∀ j : ℕ, j < n → ∀ a : ℕ, IsUnit (a : ZMod r) →
        radixLevelDigit r s j
          = radixReadout r a (radixPhaseIndex r (n - j) (radixLevelSlope r s j)
              (radixFinalStateLabel r (n - j) a))) := by
  intro r n instR hr s hs
  exact radixRecursion_recovers r n hr s hs

/-- **The read-out list has one entry per level.** -/
example : ∀ (r n s : ℕ), (radixReadouts r n s).length = n := by
  intro r n s
  exact radixReadouts_length r n s

/-- **The read-out at a concrete instance.**  At `N = 27` the recursion
reads the three base-`3` digits of the hidden shift `5` — `2`, `1`, `0` — and
they reassemble to `5`. -/
example : radixReadouts 3 3 5 = [2, 1, 0] ∧
    radixReadoutValue 3 (radixReadouts 3 3 5) = 5 := by
  decide

/-- **The level read-out at a concrete instance.**  The second level of
the recursion at `N = 27` reads the digit `1` of the hidden shift `5`; it is
the Algorithm 3 read-out of the final state of index `1` at the sub-order
`3^2 = 9` with the level slope `5 / 3 = 1`. -/
example : radixLevelSlope 3 5 1 = 1 ∧ radixLevelDigit 3 5 1 = 1 ∧
    radixPhaseIndex 3 2 1 (radixFinalStateLabel 3 2 1) = 1 ∧
    radixReadout 3 1 1 = 1 ∧
    radixLevelDigit 3 5 1
      = radixReadout 3 1 (radixPhaseIndex 3 2 (radixLevelSlope 3 5 1)
          (radixFinalStateLabel 3 2 1)) := by
  decide +kernel

/-! ## The cost shape of the radix recursion -/

/-- **The cost shape of the recursion at full generality.**  The `n` levels
of the radix recursion cost at most `3^{√(2n)}·(n+1)²` fresh records — the
shape the `RadixRecoveryEndpoint` charges for the radix endpoint. -/
example : ∀ (_r n : ℕ) (_hn : 1 ≤ n),
    (radixRecursionRecords n : ℝ)
      ≤ (3 : ℝ) ^ Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) + 1) ^ 2 := by
  intro r n hn
  exact radixRecursionRecords_le r n hn

/-- **A level of the recursion costs at most the order's budget.** -/
example : ∀ (_r n j : ℕ) (_hj : j < n),
    (radixLevelRecords n j : ℝ)
      ≤ (3 : ℝ) ^ Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) + 1) := by
  intro r n j hj
  exact radixLevelRecords_le r n j hj

/-! ## The ledger of the radix recursion -/

/-- **The recursion ledger.**  Its sampling,
query, comparison, bit-time and workspace accounts are mutually consistent,
and the two shapes the `RadixRecoveryEndpoint` charges for the radix
endpoint hold: the query count is `O(3^{√(2n)}·(n+1)^k)` and the classical
bit-time is `O(queries·(log(queries+2))^k)`. -/
example : ∀ (r n : ℕ) (_hr : 2 ≤ r) (_hn : 1 ≤ n),
    (radixRecursionLedger r n).samples ≤ (radixRecursionLedger r n).queries ∧
      sortCompareSteps (radixRecursionLedger r n).samples
        ≤ (radixRecursionLedger r n).comparisons ∧
      sortBitOps (radixRecursionLedger r n).samples (radixRecursionLedger r n).integerBits
        ≤ (radixRecursionLedger r n).bitOps ∧
      0 < (radixRecursionLedger r n).workspaceBits ∧
      ((radixRecursionLedger r n).queries : ℝ)
        ≤ radixBudgetConstant r * 3 ^ Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) + 1) ^ 4 ∧
      ((radixRecursionLedger r n).bitOps : ℝ)
        ≤ radixBudgetConstant r * ((radixRecursionLedger r n).queries : ℝ)
            * (Real.log (((radixRecursionLedger r n).queries : ℝ) + 2)) ^ 4 := by
  intro r n hr hn
  exact radixRecursionLedger_budget r n hr hn

/-- **The trial-amplified recursion ledger.**  The
descent retry schedule multiplies the recursion's record count by
`1000·(n+1)`, and the budget constant absorbs it: the query count and the
classical bit-time keep the shapes the `RadixRecoveryEndpoint`
charges. -/
example : ∀ (r n : ℕ) (_hr : 2 ≤ r) (_hn : 1 ≤ n),
    (radixAmplifiedLedger r n).samples ≤ (radixAmplifiedLedger r n).queries ∧
      sortCompareSteps (radixAmplifiedLedger r n).samples
        ≤ (radixAmplifiedLedger r n).comparisons ∧
      sortBitOps (radixAmplifiedLedger r n).samples (radixAmplifiedLedger r n).integerBits
        ≤ (radixAmplifiedLedger r n).bitOps ∧
      0 < (radixAmplifiedLedger r n).workspaceBits ∧
      ((radixAmplifiedLedger r n).queries : ℝ)
        ≤ radixBudgetConstant r * 3 ^ Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) + 1) ^ 4 ∧
      ((radixAmplifiedLedger r n).bitOps : ℝ)
        ≤ radixBudgetConstant r * ((radixAmplifiedLedger r n).queries : ℝ)
            * (Real.log (((radixAmplifiedLedger r n).queries : ℝ) + 2)) ^ 4 := by
  intro r n hr hn
  exact ⟨radixAmplifiedLedger_samples_le_queries r n, radixAmplifiedLedger_comparisons r n,
    radixAmplifiedLedger_bitOps_account r n, radixAmplifiedLedger_workspace r n,
    radixAmplifiedLedger_queries_le r n hr hn,
    radixAmplifiedLedger_bitOps_le r n hr hn⟩

/-- **The trial-amplified recursion costs at most the trial schedule
times the plain recursion.** -/
example : ∀ (n : ℕ),
    radixAmplifiedRecords n ≤ 1000 * (n + 1) * radixRecursionRecords n := by
  intro n
  exact radixAmplifiedRecords_le n

/-- **The budget constant is positive and pays for the trial schedule.**
The constant is `C = 1000·(1 + 2·(log r / log 2 + 1) / (log 2 · (log 3)³))`. -/
example : ∀ (r : ℕ) (_hr : 1 ≤ r), 1 ≤ radixBudgetConstant r ∧
    1000 ≤ radixBudgetConstant r := by
  intro r hr
  exact ⟨radix_budgetConstant_pos r hr, radix_budgetConstant_ge_1000 r hr⟩

/-! ## The quantum state transport and the radix recovery program

The read-out of Algorithm 3, step 3 reads the *phase* of a final state.  The
consumer below checks that the phase the read-out consumes is the phase the
*actual* record carries at an arbitrary order `N` (the general-`N` record
factorisation of the shared layer), that the state tomography reads the index
of the root of unity the record carries, and that the actual radix recovery
program never reports a shift other than the hidden one. -/

/-- **The general-`N` record factorisation is the shared law.**  The
actual record with label `k` is, up to a nonzero payload factor, the family
state `|ψ_k⟩` — at an arbitrary order `N`, not only at a power of two. -/
example : ∀ (N : ℕ) [NeZero N] {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (f : DihedralReg N → S) (s : ZMod N) (k : ZMod N),
    DihedralReflectionHides N f s →
      ∃ γ : S → ℂ, (∑ z, ‖γ z‖ ^ 2) = 1 / (N : ℝ) ∧
        ∀ t z, dihedralRecordJoint N f ((k, t), z) = γ z * dihedralQubitState N s k t := by
  intro N instN S instF instDec instAdd f s k hf
  exact radixRecordFactor N f s hf k

/-- **The record at a label carries the phase of that label.**  The phase
ratio of the actual record at the label `k` is the root of unity `ω_N^{s·k}`;
this is the transport the radix read-out of Algorithm 3, step 3 needs. -/
example : ∀ (N : ℕ) [NeZero N] {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (f : DihedralReg N → S) (s : ZMod N) (k : ZMod N) (z : S),
    DihedralReflectionHides N f s →
      (fun b => dihedralRecordJoint N f ((k,b),z)) = 0 ∨
        ∃ c : ℂ, c ≠ 0 ∧
          (fun b => dihedralRecordJoint N f ((k,b),z))
            = c • (fun b => cond b (dihedralQubitPhase N s k) 1) := by
  intro N instN S instF instDec instAdd f s k z hf
  exact radixRecordPhaseRatio N f s hf k false z

/-- **The state tomography reads the index of the root of unity.**  The
tomography of an observed branch state that carries the `r`-th root of unity
`ω_r^t` reads the index `t`. -/
example : ∀ (r : ℕ) [NeZero r] (t : ZMod r) (χ : QState Bool),
    radixBranchPhase χ = some (radixRootOfUnity r t.val) →
      radixTomographyIndex r χ = some t := by
  intro r instR t χ hphase
  exact radixTomographyIndex_of r t χ hphase

/-- **The actual radix recovery program never reports a wrong shift.**
The wrong-answer mass of the program of Algorithm 3, step 3 is zero at every
shift other than the hidden one. -/
example : ∀ (r n : ℕ) [NeZero r] (_hr : 2 ≤ r) (_hn : 1 ≤ n)
    {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S] (f : DihedralReg (r ^ n) → S)
    (s : ZMod (r ^ n)) (m p : ℕ) (u : ZMod r),
    DihedralReflectionHides (r ^ n) f s → u ≠ s.val % r →
      (radixRecoveryRun f r n m p) (some u) = 0 := by
  intro r n instR hr hn S instF instDec instAdd f s m p u hf hu
  exact radixRecoveryRun_wrong_zero r n hr hn f s hf m p u hu

/-- **The radix recovery program decides the hidden shift.**  On every
observed record list the program either reports nothing or reports the hidden
shift modulo `r`. -/
example : ∀ (r n : ℕ) [NeZero r] (_hr : 2 ≤ r) (_hn : 1 ≤ n)
    {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S] (f : DihedralReg (r ^ n) → S)
    (s : ZMod (r ^ n)) (p : ℕ) (L : List (ZMod (r ^ n) × S)),
    DihedralReflectionHides (r ^ n) f s →
      (radixRecoveryDecide f r n p L = none ∨
        radixRecoveryDecide f r n p L = some (s.val % r)) := by
  intro r n instR hr hn S instF instDec instAdd f s p L hf
  exact radixRecoveryDecide_value r n hr hn f s hf p L

/-! ## The index-`r` subgroup reduction of Algorithm 3, step 3 -/

/-- **The subgroup embedding carries the reflection.**  The index-`r`
subgroup selected by the digit `b` carries the reflection of the *quotient*
slope: the lower-order slope of the recursion is the quotient of the
upper-order one. -/
example : ∀ (r N : ℕ) (_hr : r ∣ N) (_hN : 0 < N) (b : ℕ) (t : ZMod (N / r))
    (p : DihedralReg (N / r)),
    radixSubgroupEmbedding r N b (dihedralReflect (N / r) t p)
      = dihedralReflect N (radixLift r N b t) (radixSubgroupEmbedding r N b p) := by
  intro r N hr hN b t p
  exact radixEmbedding_reflect r N hr hN b t p

/-- **The hiding promise survives the descent.**  The oracle restricted to
the index-`r` subgroup selected by the digit `s mod r` hides the quotient
slope `s / r` in `D_{N/r}`. -/
example : ∀ (r N : ℕ) (_hr : r ∣ N) (_hN : 0 < N) {S : Type}
    (f : DihedralReg N → S) (s : ZMod N),
    DihedralReflectionHides N f s →
      DihedralReflectionHides (N / r)
        (radixRestrictedOracle r N (s.val % r) f) (s.val / r : ZMod (N / r)) := by
  intro r N hr hN S f s hf
  exact radixRestriction_hides_div r N hr hN f s hf

/-- **The digit selects the subgroup.**  The hidden reflection of slope
`s` is carried by the index-`r` subgroup selected by the digit `s mod r`, and
by no other one. -/
example : ∀ (r N : ℕ) (_hr : r ∣ N) (_hN : 0 < N) (b : ℕ) (_hb : b < r) (s : ZMod N),
    (∃ a : ZMod (N / r), radixSubgroupEmbedding r N b (a, true) = ((s.val : ZMod N), true))
      ↔ s.val % r = b := by
  intro r N hr hN b hb s
  exact radixEmbedding_hidden_mem r N hr hN b hb s

/-- **The level digit is the residue that selects the subgroup.**  The
digit read at level `j` of the recursion is the residue of the level-`j` slope
modulo the radix. -/
example : ∀ (r : ℕ) (_hr : 0 < r) (s j : ℕ),
    (radixLevelDigit r s j).val = radixLevelSlope r s j % r := by
  intro r hr s j
  exact radixLevelDigit_spec r hr s j

/-- **The quantum transport of the recursion.**  The record of the
restricted experiment carries the phase of the reduced slope `s / r`. -/
example : ∀ (r N : ℕ) (_hr : r ∣ N) (_hN : 0 < N) [NeZero (N / r)]
    {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (f : DihedralReg N → S) (s : ZMod N) (k : ZMod (N / r)) (z : S),
    DihedralReflectionHides N f s →
      ((fun b => dihedralRecordJoint (N / r) (radixRestrictedOracle r N (s.val % r) f) ((k, b), z)) = 0 ∨
        ∃ c : ℂ, c ≠ 0 ∧
          (fun b => dihedralRecordJoint (N / r) (radixRestrictedOracle r N (s.val % r) f) ((k, b), z))
            = c • (fun b => cond b (dihedralQubitPhase (N / r) (s.val / r : ZMod (N / r)) k) 1)) := by
  intro r N hr hN instN S instF instDec instAdd f s k z hf
  exact radixRestrictedPhaseRatio r N hr hN f s hf k false z

/-! ### A concrete descent of the radix recursion -/

/-- The concrete instance of the descent: at order `N = 9` with radix `r = 3`
the hidden slope `s = 5` has digit `5 mod 3 = 2` and quotient `5 / 3 = 1`. -/
example : (5 : ZMod 9).val % 3 = 2 ∧ (5 : ZMod 9).val / 3 = 1 := by
  decide

/-- At order `N = 9` with radix `r = 3` and digit `b = 2`, the subgroup
embedding multiplies the lower-order label by `3` and offsets the reflection
part by the digit. -/
example : radixSubgroupEmbedding 3 9 2 (1, false) = (3, false)
    ∧ radixSubgroupEmbedding 3 9 2 (1, true) = (5, true)
    ∧ radixSubgroupEmbedding 3 9 2 (0, true) = (2, true) := by
  decide

/-- At order `N = 9` with radix `r = 3`, the hidden reflection of slope `5` is
carried by the subgroup selected by the digit `2`: its reflected element
`(5, true)` is the image of the lower-order label `1`. -/
example : ∃ a : ZMod 3, radixSubgroupEmbedding 3 9 2 (a, true) = ((5 : ZMod 9), true) := by
  refine ⟨1, ?_⟩
  decide

/-- At order `N = 9` with radix `r = 3`, the concrete hiding instance of slope
`5` restricted to the digit-`2` subgroup hides the quotient slope `1`. -/
example : DihedralReflectionHides 3
    (radixRestrictedOracle 3 9 2 (hidingInstance 9 5)) 1 := by
  exact radixRestriction_hides_div 3 9 (by decide) (by decide) (hidingInstance 9 5)
    (5 : ZMod 9) (hidingInstance_hides 9 5)

/-- At order `N = 9` with radix `r = 3`, the level-`0` digit of the slope `5`
is `2` and the level-`1` digit is `1`: the base-`3` digits of the slope. -/
example : (radixLevelDigit 3 5 0).val = 2 ∧ (radixLevelDigit 3 5 1).val = 1 := by
  decide

/-! ### The general-radix recursion as one execution

The general-radix version of Algorithm 3 step 3: the descent step at the
*orders of the recursion*, the one execution that reads the `n` base-`r` digits
and reassembles the hidden shift, and the zero wrong-answer mass of that
execution. -/

/-- The descent step at the orders of the recursion: with radix `r = 3` and one
level below, the step embedding multiplies the lower-order label by `3` and
offsets the reflection part by the digit, and the step lift rebuilds the
upper-order slope from the digit and the lower-order slope. -/
example : radixStepEmbedding 3 1 2 (1, false) = (3, false)
    ∧ radixStepEmbedding 3 1 2 (1, true) = (5, true)
    ∧ radixStepLift 3 1 2 (1 : ZMod 3) = (5 : ZMod 9) := by
  decide

/-- The step lift is injective: the lower-order slope is determined by the
digit and the upper-order slope. -/
example : ∀ (r n : ℕ) (_hr : 0 < r) (b : ℕ) (_hb : b < r) (s' t : ZMod (r ^ n)),
    radixStepLift r n b s' = radixStepLift r n b t → s' = t := by
  intro r n hr b hb s' t h
  have : NeZero r := ⟨by omega⟩
  have : NeZero (r ^ n) := NeZero.pow
  apply ZMod.val_injective (r ^ n)
  have hv : (radixStepLift r n b s').val = (radixStepLift r n b t).val := congrArg ZMod.val h
  rw [radixStepLift_val r n hr b hb s', radixStepLift_val r n hr b hb t] at hv
  exact Nat.mul_left_cancel hr (Nat.add_right_cancel hv)

/-- The step oracle at the recursion's orders hides the quotient slope: at
order `9` with radix `3` the digit-`2` subgroup hides the quotient `5 / 3 = 1`
of the hidden slope `5`. -/
example : DihedralReflectionHides 3
    (radixStepOracle 3 1 2 (hidingInstance 9 5)) (1 : ZMod 3) := by
  have hlift : radixStepLift 3 1 2 (1 : ZMod 3) = (5 : ZMod 9) := by decide
  refine radixStepOracle_hides 3 1 (by decide) 2 (by decide) (hidingInstance 9 5)
    (1 : ZMod 3) ?_
  rw [hlift]
  exact hidingInstance_hides 9 5

/-- At order one the recursion has no level to read and reports the only
possible slope. -/
example : radixRecursionRun 3 0 4 2 (fun _ => (0 : ZMod 1)) = pure (some (0 : ZMod 1)) := by
  exact radixRecursionRun_zero 3 4 2 (fun _ => (0 : ZMod 1))

/-- One level of the recursion is the level that reads the digit and descends
into the subgroup the digit selects. -/
example : ∀ (f : DihedralReg 3 → ZMod 3),
    radixRecursionRun 3 1 4 2 f
      = radixRecursionLevel 3 0 4 2 f
          (fun b => radixRecursionRun 3 0 4 2 (radixStepOracle 3 0 b f)) := by
  intro f
  exact radixRecursionRun_succ 3 0 4 2 f

/-- **The general-radix whole-slope recursion never reports a wrong slope.**
For every radix `r ≥ 2`, every number of levels `n`, every oracle hiding the
slope `s`, and every other slope `u`, the wrong-answer mass of the one
execution that reads the `n` base-`r` digits and reassembles the hidden shift
is zero. -/
example : ∀ (r : ℕ) [NeZero r] (_hr : 2 ≤ r) (n : ℕ) (f : DihedralReg (r ^ n) → ZMod (r ^ n))
    (s : ZMod (r ^ n)) (_hf : DihedralReflectionHides (r ^ n) f s) (m p : ℕ)
    (u : ZMod (r ^ n)), u ≠ s → (radixRecursionRun r n m p f) (some u) = 0 := by
  intro r inst hr n f s hf m p u hu
  exact radixRecursionRun_wrong_zero r hr n f s hf m p u hu

/-- The wrong-answer mass of the whole recursion at a concrete instance: at
order `9` with radix `3` the hidden slope `5` is the only slope the execution
can report. -/
example : (radixRecursionRun 3 2 4 2 (hidingInstance 9 5)) (some (2 : ZMod 9)) = 0 := by
  exact radixRecursionRun_wrong_zero 3 (by decide) 2 (hidingInstance 9 5) (5 : ZMod 9)
    (hidingInstance_hides 9 5) 4 2 (2 : ZMod 9) (by decide)

/-! ## The quantum extraction of the radix sieve (Algorithm 3, step 2) -/

/-- **The quantum extraction of a pair of records is a fair coin.**  At a
general modulus `N` the summand extraction of the pair of states at the
labels `k` and `ℓ` — the CNOT and the computational measurement of the
target that Algorithm 3, step 2 performs — yields its two outcomes with equal
probability, for every unit rescaling of the two input states. -/
example : ∀ (N : ℕ) [NeZero N] (s k ℓ : ZMod N) (u u' : ℂ),
    ‖u‖ = 1 → ‖u'‖ = 1 →
    (h1 : Normalized (u • dihedralQubitState N s k)) →
    (h2 : Normalized (u' • dihedralQubitState N s ℓ)) →
    (dihedralExtraction (u • dihedralQubitState N s k) (u' • dihedralQubitState N s ℓ)
      h1 h2).map Prod.fst = PMF.uniformOfFintype' Bool := by
  intro N inst s k ℓ u u' hu hu' h1 h2
  exact radixQuantumExtract_sign s k ℓ u u' hu hu'

/-- **The quantum extraction yields the sum child or the difference child.**
At order `9` the extraction of the pair of states at the labels `2` and `7`
yields, with positive mass, the family state of the sum child `2 + 7 = 0` or
of the difference child `2 - 7 = 4`. -/
example : ∀ (b : Bool) (ξ : QState Bool) (hξ : Normalized ξ),
    (dihedralExtraction (dihedralQubitState 9 (5 : ZMod 9) (2 : ZMod 9))
      (dihedralQubitState 9 (5 : ZMod 9) (7 : ZMod 9))
      (normalized_dihedralQubitState 9 (5 : ZMod 9) (2 : ZMod 9))
      (normalized_dihedralQubitState 9 (5 : ZMod 9) (7 : ZMod 9))) (b, ⟨ξ, hξ⟩) ≠ 0 →
    (b = false ∧ ∃ u : ℂ, ‖u‖ = 1 ∧
      ξ = u • dihedralQubitState 9 (5 : ZMod 9) ((2 : ZMod 9) + (7 : ZMod 9))) ∨
      (b = true ∧ ∃ u : ℂ, ‖u‖ = 1 ∧
        ξ = u • dihedralQubitState 9 (5 : ZMod 9) ((2 : ZMod 9) - (7 : ZMod 9))) := by
  intro b ξ hξ h
  exact radixQuantumExtract_outcome (5 : ZMod 9) (2 : ZMod 9) (7 : ZMod 9) b ξ hξ h

/-- **The extracted child carries the phase of its label.**  At order `9` the
phase ratio of the extracted child is the phase of the child label, so the
phase the sieve's cancellation relies on is the phase the read-out of
Algorithm 3 step 3 measures. -/
example : ∀ (b : Bool) (ξ : QState Bool), Normalized ξ →
    (b = false ∧ ∃ u : ℂ, ‖u‖ = 1 ∧
      ξ = u • dihedralQubitState 9 (5 : ZMod 9) ((2 : ZMod 9) + (7 : ZMod 9))) ∨
      (b = true ∧ ∃ u : ℂ, ‖u‖ = 1 ∧
        ξ = u • dihedralQubitState 9 (5 : ZMod 9) ((2 : ZMod 9) - (7 : ZMod 9))) →
    radixBranchPhase ξ
      = some (dihedralQubitPhase 9 (5 : ZMod 9)
        (if b then (2 : ZMod 9) - (7 : ZMod 9) else (2 : ZMod 9) + (7 : ZMod 9))) := by
  intro b ξ hξ h
  exact radixQuantumExtract_phase (5 : ZMod 9) (2 : ZMod 9) (7 : ZMod 9) b ξ hξ h

/-- **The law of the child label of the quantum extraction.**  The child the
extraction produces is the sum child with probability `1/2` and the difference
child with probability `1/2`. -/
example : (radixQuantumExtractLaw (2 : ZMod 9) (7 : ZMod 9))
      (false, (2 : ZMod 9) + (7 : ZMod 9)) = 1 / 2 ∧
    (radixQuantumExtractLaw (2 : ZMod 9) (7 : ZMod 9))
      (true, (2 : ZMod 9) - (7 : ZMod 9)) = 1 / 2 := by
  exact radixQuantumExtract_law (2 : ZMod 9) (7 : ZMod 9)

/-- **The two children of the quantum extraction are the model's two
children.**  The sum child and the difference child are read in `ZMod N` at
the labels the model's expected child value reads. -/
example : ((2 : ZMod 9) + (7 : ZMod 9)).val = (2 + 7) % 9 ∧
    ((2 : ZMod 9) - (7 : ZMod 9)).val = (2 + 9 - 7) % 9 ∧
    radixQuantumChildren (2 : ZMod 9) (7 : ZMod 9)
      = ((2 : ZMod 9) + (7 : ZMod 9), (2 : ZMod 9) - (7 : ZMod 9)) := by
  refine ⟨?_, radix_diff_child_val 9 (2 : ZMod 9) (7 : ZMod 9), rfl⟩
  decide

/-- **The expected value of the quantum child is the paper's expected child
value.**  For every radix `r ≥ 2`, every order `r^n` and every pair of labels
below it, the mean of the two quantum children's values is the quantity the
paper's equation (4) bounds. -/
example : ∀ (r n k ℓ : ℕ), 2 ≤ r → 1 ≤ n → k < r ^ n → ℓ < r ^ n →
    (radixValue r n ((↑k + ↑ℓ : ZMod (r ^ n)).val)
      + radixValue r n ((↑k - ↑ℓ : ZMod (r ^ n)).val)) / 2
      = radixExpectedChildValue r n k ℓ := by
  intro r n k ℓ hr hn hk hℓ
  exact radixExpectedChildValue_quantum r n k ℓ hr hn hk hℓ

/-- The expected value of the quantum child at a concrete instance: at order
`9` with radix `3` the pair of labels `2` and `7` has the mean of the two
children's values as the paper's expected child value. -/
example : (radixValue 3 2 ((↑2 + ↑7 : ZMod 9).val)
      + radixValue 3 2 ((↑2 - ↑7 : ZMod 9).val)) / 2
      = radixExpectedChildValue 3 2 2 7 := by
  exact radixExpectedChildValue_quantum 3 2 2 7 (by decide) (by decide) (by decide) (by decide)

/-- **The greedy model is the optimistic branch of the quantum extraction.**
The deterministic greedy child of the model is worth at least the expected
value of the child the quantum extraction produces, so the value argument of
§4 is conservative for the actual quantum sieve. -/
example : ∀ (r n k ℓ : ℕ), 2 ≤ r → 1 ≤ n → k < r ^ n → ℓ < r ^ n →
    radixExpectedChildValue r n k ℓ ≤ radixValue r n (radixGreedyChild r (r ^ n) k ℓ) := by
  intro r n k ℓ hr hn hk hℓ
  exact radixGreedyChild_value_ge_expected r n k ℓ hr hn hk hℓ

/-- The optimistic-model certificate at a concrete instance: at order `9` with
radix `3` the greedy child of the pair `2` and `7` is worth at least the
expected value of the quantum child. -/
example : radixExpectedChildValue 3 2 2 7 ≤ radixValue 3 2 (radixGreedyChild 3 9 2 7) := by
  exact radixGreedyChild_value_ge_expected 3 2 2 7 (by decide) (by decide) (by decide) (by decide)

/-! ## The value of the quantum period of the radix sieve -/

/-- **The greedy child's value is the larger of the two children's values.**
At order `9` with radix `3` the greedy child of the pair of labels `2` and
`7` is worth the maximum of the two quantum children's values. -/
example : radixValue 3 2 (radixGreedyChild 3 9 2 7)
    = max (radixValue 3 2 ((2 + 7) % 9)) (radixValue 3 2 ((2 + 9 - 7) % 9)) := by
  exact radixGreedyChild_value_max 3 2 2 7 (by decide) (by decide) (by decide) (by decide)

/-- At the same instance the greedy child is the label `0`: the sum child
`(2 + 7) % 9` and the difference child `(2 + 9 - 7) % 9 = 4` both have objective
`0`, so the greedy child is the sum child. -/
example : radixGreedyChild 3 9 2 7 = (2 + 7) % 9 := by
  decide

/-- **The quantum period's expected value is the deterministic period's value
minus the gamble.**  At order `9` with radix `3` and the list `[1, 2]`, whose
greedy pair is `(1, 2)`, the quantum period's expected value is the
deterministic period's value minus the difference between the greedy child's
value and the mean of the two children's values. -/
example : radixQuantumPeriodValue 3 2 [1, 2]
    = radixGreedyPeriodValue 3 2 [1, 2]
      - (radixValue 3 2 (radixGreedyChild 3 9 1 2) - radixExpectedChildValue 3 2 1 2) := by
  exact radixQuantumPeriodValue_eq 3 2 [1, 2] 1 2 (by decide)

/-- **The gamble of the quantum period is the spread of the two children's
values.**  At the same instance the gamble is half the spread between the two
children's values. -/
example : radixGreedyPeriodValue 3 2 [1, 2] - radixQuantumPeriodValue 3 2 [1, 2]
    = |radixValue 3 2 ((1 + 2) % 9) - radixValue 3 2 ((1 + 9 - 2) % 9)| / 2 := by
  exact radixQuantumPeriod_gamble_eq 3 2 [1, 2] 1 2 (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- **The quantum period never beats the deterministic period in expectation.**
At the same instance the quantum period's expected value is at most the
deterministic period's value. -/
example : radixQuantumPeriodValue 3 2 [1, 2] ≤ radixGreedyPeriodValue 3 2 [1, 2] := by
  exact radixQuantumPeriodValue_le 3 2 (by decide) (by decide) [1, 2] 1 2 (by decide)
    (by decide) (by decide)

/-- **The gamble of one period is at most one.**  At the same instance the
gamble is at most one, for any list. -/
example : ∀ (L : List ℕ), radixGreedyPeriodValue 3 2 L - radixQuantumPeriodValue 3 2 L ≤ 1 := by
  intro L
  exact radixQuantumPeriod_gamble_le_one 3 2 L

/-- The same bound at a concrete instance: at order `9` with radix `3` and the
list `[1, 2]` the gamble is at most one. -/
example : radixGreedyPeriodValue 3 2 [1, 2] - radixQuantumPeriodValue 3 2 [1, 2] ≤ 1 := by
  exact radixQuantumPeriod_gamble_le_one 3 2 [1, 2]

/-! ## The expected change of the value over a quantum period (§4 of Theorem 5.1) -/

/-- **The greedy pair consists of two distinct labels of the α-minimising
sublist.**  At order `9` with radix `3` the greedy pairing of the list
`[1, 2]` is the pair `(1, 2)`. -/
example : radixGreedyPair 3 9 [1, 2] = some (1, 2) := by
  decide

/-- The two labels of that pair are distinct members of the α-minimising
sublist, which is the whole list here. -/
example : 1 ∈ radixMinAlphaSublist 3 [1, 2] ∧ 2 ∈ radixMinAlphaSublist 3 [1, 2]
    ∧ (1 ≠ 2) := by
  obtain ⟨h1, h2, h3⟩ := radixGreedyPair_mem 3 9 (L := [1, 2]) (k := 1) (ℓ := 2) (by decide)
  exact ⟨h1, h2, h3⟩

/-- **The quantum extraction's child is worth at least a parent.**  At order
`9` with radix `3` the pair `2` and `5` — both of objective `0` — has a
quantum child worth at least the parent. -/
example : radixValue 3 2 2 ≤ radixExpectedChildValue 3 2 2 5 := by
  exact radixExpectedChildValue_ge_parent 3 2 2 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- **The expected change of the total value over one quantum period is at
worst `-C`, with `C = 1`.**  At order `9` with radix `3` the α-minimising
sublist of `[1, 2]` is packed (`m = 1 ≤ √(2β)` with `β = 1`), so the quantum
period's expected value is at least the value of the list minus one. -/
example : radixListValue 3 2 [1, 2] - 1 ≤ radixQuantumPeriodValue 3 2 [1, 2] := by
  exact radixQuantumPeriodValue_step_lower (n := 2) (m := 1) (L := [1, 2])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      have hmin : radixMinAlpha 3 [1, 2] = 0 := by decide
      rw [hmin]
      norm_num)

/-- **The sharper form of the same claim.**  At the same instance the
expected loss of the period is at worst `1 - V(k)` for the greedy pair's
label `k = 1`. -/
example : radixListValue 3 2 [1, 2] - 1 + radixValue 3 2 1
    ≤ radixQuantumPeriodValue 3 2 [1, 2] := by
  exact radixQuantumPeriodValue_step_lower_pair (n := 2) (m := 1) (L := [1, 2])
    (k := 1) (ℓ := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (by
      have hmin : radixMinAlpha 3 [1, 2] = 0 := by decide
      rw [hmin]
      norm_num)
    (by decide)

/-- **The two coin branches of a quantum period.**  At order `9` with radix
`3` the fair coin of the quantum extraction selects the sum child `3` or the
difference child `8`. -/
example : radixQuantumPeriodStep 3 9 false [1, 2] = [3] := by
  decide

example : radixQuantumPeriodStep 3 9 true [1, 2] = [8] := by
  decide

/-- **The two coin branches average to the period's expected value.**  At the
same instance the mean of the two branches' values is the expected value of
the quantum period. -/
example : (radixListValue 3 2 (radixQuantumPeriodStep 3 9 false [1, 2])
    + radixListValue 3 2 (radixQuantumPeriodStep 3 9 true [1, 2])) / 2
    = radixQuantumPeriodValue 3 2 [1, 2] := by
  exact radixQuantumPeriodValue_avg 3 2 [1, 2]

/-- **The period conditions hold at the instance.**  The list `[1, 2]` at
order `9` satisfies the conditions of one period: its labels are below `9`,
non-zero, distinct and not the same state up to sign; its α-minimising
sublist is packed with `m = 1`; and the greedy pairing cancels one further
trit. -/
example : RadixPeriodConditions 2 [1, 2] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · refine ⟨1, by decide, ?_, by decide⟩
    have hmin : radixMinAlpha 3 [1, 2] = 0 := by decide
    rw [hmin]
    norm_num
  · refine ⟨1, 2, by decide, by decide⟩

/-- **The expected value of the quantum run.**  Over one quantum period the
expected total value is at least the value of the list minus one. -/
example : radixListValue 3 2 [1, 2] - 1 ≤ radixQuantumRunValue 3 2 (3 ^ 2) 1 [1, 2] := by
  have hcond : RadixQuantumRunConditions 2 1 [1, 2] := by
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · decide
      · decide
      · decide
      · decide
      · refine ⟨1, by decide, ?_, by decide⟩
        have hmin : radixMinAlpha 3 [1, 2] = 0 := by decide
        rw [hmin]
        norm_num
      · refine ⟨1, 2, by decide, by decide⟩
    · intro b
      exact trivial
  have h := radixQuantumSieve_value_lower 2 (by decide) 1 hcond
  norm_num at h ⊢
  exact h

/-! ## The leaves of the quantum run and the final-state count -/

/-- **The leaves of the quantum run.**  With no period the run is the initial
list; with one period the two coin branches give the sum child `3` and the
difference child `8`. -/
example : radixQuantumLeaves 3 9 0 [1, 2] = [[1, 2]] := by
  decide

example : radixQuantumLeaves 3 9 1 [1, 2] = [[3], [8]] := by
  decide

/-- **The number of leaves of the quantum run.**  One leaf per coin sequence,
hence `2^p` of them. -/
example : (radixQuantumLeaves 3 9 1 [1, 2]).length = 2 ^ 1 := by
  exact radixQuantumLeaves_length 3 9 1 [1, 2]

example : (radixQuantumLeaves 3 9 2 [1, 2]).length = 2 ^ 2 := by
  exact radixQuantumLeaves_length 3 9 2 [1, 2]

/-- **The labels a quantum period produces stay below the order.** -/
example : ∀ k ∈ radixQuantumPeriodStep 3 9 true [1, 2], k < 9 := by
  have hL : ∀ j ∈ [1, 2], j < 9 := by
    intro j hj
    simp at hj
    omega
  intro k hk
  exact radixQuantumPeriodStep_labels_lt 3 9 (by decide) hL true k hk

/-- **The leaves of the quantum run stay below the order.** -/
example : ∀ leaf ∈ radixQuantumLeaves 3 9 1 [1, 2], ∀ k ∈ leaf, k < 9 := by
  have hL : ∀ j ∈ [1, 2], j < 9 := by
    intro j hj
    simp at hj
    omega
  intro leaf hleaf k hk
  exact radixQuantumLeaves_labels_lt 3 9 (by decide) 1 hL leaf hleaf k hk

/-- **The expected value of the quantum run is the mean of the values of its
leaves.** -/
example : radixQuantumRunValue 3 2 9 1 [1, 2]
    = ((radixQuantumLeaves 3 9 1 [1, 2]).map (radixListValue 3 2)).sum
      / (radixQuantumLeaves 3 9 1 [1, 2]).length := by
  exact radixQuantumRunValue_eq_mean 3 2 9 1 [1, 2]

/-- **The quantum sieve produces at least one final state on average.**  This
is the paper's own conclusion of §4, in the general form: the initial list is
fresh and worth at least `n`, every quantum period destroys at most one of
value in expectation, and the labels that survive are final states, each
worth one.  Hence some coin sequence produces a final state. -/
example : ∀ (n : ℕ) (_hn : 1 ≤ n) (_L : List ℕ),
    (∀ k ∈ _L, k < 3 ^ n) → (_L.length = radixFreshRecords n) →
    RadixQuantumRunConditions n (n - 1) _L →
    (∀ leaf ∈ radixQuantumLeaves 3 (3 ^ n) (n - 1) _L,
      ∀ k ∈ leaf, radixFinalTest 3 n k) →
    ∃ leaf ∈ radixQuantumLeaves 3 (3 ^ n) (n - 1) _L, 1 ≤ leaf.length := by
  intro n hn L hL hlen hp hfinal
  exact radixQuantumSieve_final_states n hn hL hlen hp hfinal


/-! ## The final states of the radix sieve, and the read-out of the digit -/

/-- **The final states are the labels of maximal objective.**  Below
`N = r^n` a label passes the final-label test of Algorithm 3 step 3 exactly
when its radix objective is `n - 1`, the largest an objective can take below
`N`. -/
example : ∀ (r n k : ℕ) (_hr : 2 ≤ r) (_hn : 2 ≤ n) (_hk : k < r ^ n),
    (radixFinalTest r n k ↔ radixAlpha r k = n - 1) := by
  intro r n k hr hn hk
  exact radixFinalState_alpha r n k hr hn hk

/-- **The final state of index `1` at `N = 9` has the maximal objective.** -/
example : radixAlpha 3 (radixFinalStateLabel 3 2 1) = 1 := by
  exact radixFinalStateLabel_alpha 3 2 1 (by omega) (by omega) (by omega) (by omega)

/-- **The final states of `N = 9` are the labels `3` and `6`.** -/
example : radixFinalTest 3 2 3 ∧ radixFinalTest 3 2 6 ∧ ¬ radixFinalTest 3 2 1 := by
  constructor
  · show 3 ^ (2 - 1) ∣ 3 ∧ 3 ≠ 0
    simp
  constructor
  · show 3 ^ (2 - 1) ∣ 6 ∧ 6 ≠ 0
    simp
  · show ¬ (3 ^ (2 - 1) ∣ 1 ∧ 1 ≠ 0)
    simp

/-- **A final state is kept by the period while the minimal objective of the
list is below `n - 1`.**  The period of Algorithm 3 step 2 keeps the labels
whose objective is above the minimum, and a final state has the maximal
objective. -/
example : ∀ (r n : ℕ) (_hr : 2 ≤ r) (_hn : 2 ≤ n) {L : List ℕ}
    (_hL : ∀ k ∈ L, k < r ^ n) {k : ℕ} (_hk : k ∈ L) (_hfinal : radixFinalTest r n k)
    (_hmin : radixMinAlpha r L < n - 1), k ∈ radixKeptLabels r L := by
  intro r n hr hn L hL k hk hfinal hmin
  exact radixFinal_kept r n hr hn hL hk hfinal hmin

/-- **At `N = 9` the period keeps the final state `3` of the list `[1, 3]`.** -/
example : 3 ∈ radixKeptLabels 3 [1, 3] := by
  have hL : ∀ k ∈ ([1, 3] : List ℕ), k < 9 := by
    intro k hk
    simp at hk
    omega
  have hfinal : radixFinalTest 3 2 3 := by
    show 3 ^ (2 - 1) ∣ 3 ∧ 3 ≠ 0
    simp
  have hmin : radixMinAlpha 3 [1, 3] < 1 := by decide
  exact radixFinal_kept 3 2 (by omega) (by omega) hL (by simp) hfinal hmin

/-- **The greedy child of two distinct final states is a final state.**  The
difference of two distinct final states is again a multiple of `N/r`, so the
child the greedy pairing extracts is again a final state. -/
example : ∀ (r N n k ℓ : ℕ) (_hr : 2 ≤ r) (_hn : 2 ≤ n) (_hN : N = r ^ n)
    (_hklt : k < N) (_hℓlt : ℓ < N)
    (_hfinalk : radixFinalTest r n k) (_hfinalℓ : radixFinalTest r n ℓ) (_hne : k ≠ ℓ),
    radixFinalTest r n (radixGreedyChild r N k ℓ) := by
  intro r N n k ℓ hr hn hN hklt hℓlt hfinalk hfinalℓ hne
  exact radixGreedyChild_final r N n k ℓ hr hn hN hklt hℓlt hfinalk hfinalℓ hne

/-- **At `N = 9` the greedy child of the two final states `3` and `6` is a
final state.**  The difference child of `3` and `6` is `6`, which is the
final state of index `2`. -/
example : radixFinalTest 3 2 (radixGreedyChild 3 9 3 6) := by
  have h3 : radixFinalTest 3 2 3 := by
    show 3 ^ (2 - 1) ∣ 3 ∧ 3 ≠ 0
    simp
  have h6 : radixFinalTest 3 2 6 := by
    show 3 ^ (2 - 1) ∣ 6 ∧ 6 ≠ 0
    simp
  exact radixGreedyChild_final 3 9 2 3 6 (by omega) (by omega) rfl (by omega) (by omega)
    h3 h6 (by omega)

/-- **A final state survives the run of the sieve.**  If the initial list
carries a final state and the run never dies, then every list of the run
carries a final state. -/
example : ∀ (r N n p : ℕ) (_hr : 2 ≤ r) (_hn : 2 ≤ n) (_hN : N = r ^ n) {L : List ℕ}
    (_hL : ∀ k ∈ L, k < N)
    (_hinit : ∃ k ∈ L, radixFinalTest r n k)
    (_hne : ∀ q, q ≤ p → radixSieveRun r N q L ≠ []),
    ∃ k ∈ radixSieveRun r N p L, radixFinalTest r n k := by
  intro r N n p hr hn hN L hL hinit hne
  exact radixSieveRun_has_final r N n p hr hn hN hL hinit hne

/-- **The survivors of the run are the final states.**  The paper's period
conditions make the minimal objective of the run rise by one per period; once
it has reached `n - 1` every label of the run is a final state. -/
example : ∀ (n p : ℕ) (_hn : 2 ≤ n) {L : List ℕ} (_hL : ∀ k ∈ L, k < 3 ^ n)
    (_hp : ∀ q, q < p → RadixPeriodConditions n (radixSieveRun 3 (3 ^ n) q L))
    (_hprog : radixMinAlpha 3 L + p ≥ n - 1),
    ∀ k ∈ radixSieveRun 3 (3 ^ n) p L, radixFinalTest 3 n k := by
  intro n p hn L hL hp hprog
  exact radixSieveRun_final_labels n p hn hL hp hprog

/-- **The sieve ends with a final state.**  The progress bound of the paper's
periods replaces the hypothesis that the survivors of the run are final
states: the hypothesis is now derived, not assumed. -/
example : ∀ (n p : ℕ) (_hn : 2 ≤ n) {L : List ℕ} (_hL : ∀ k ∈ L, k < 3 ^ n)
    (_hinit : (n : ℝ) ≤ radixListValue 3 n L)
    (_hp : ∀ q, q < p → RadixPeriodConditions n (radixSieveRun 3 (3 ^ n) q L))
    (_hprog : radixMinAlpha 3 L + p ≥ n - 1),
    1 ≤ (radixSieveRun 3 (3 ^ n) p L).length := by
  intro n p hn L hL hinit hp hprog
  exact radixSieve_final_states_of_progress n p hn hL hinit hp hprog

/-- **The read-out of a final state reads the digit.**  For a prime radix the
index of the final state is a unit, so the state tomography of a final state
always reads the hidden shift modulo `r`. -/
example : ∀ (r n : ℕ) [NeZero r] (_hr : 2 ≤ r) (_hn : 1 ≤ n) (_hrp : r.Prime)
    {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S] (f : DihedralReg (r ^ n) → S)
    (s : ZMod (r ^ n)) (_hf : DihedralReflectionHides (r ^ n) f s)
    (k : ZMod (r ^ n)) (z : S) (_hklt : k.val < r ^ n) (_htest : radixFinalTest r n k.val)
    (_hamp : (fun b => dihedralRecordJoint (r ^ n) f ((k, b), z)) ≠ 0),
    radixRecoveryReadout f r n k z = some (s.val % r) := by
  intro r n instR hr hn hrp S instF instDec instAdd f s hf k z hklt htest hamp
  exact radixRecoveryReadout_reads r n hr hn hrp f s hf k z hklt htest hamp

/-- **The decision of the radix recovery program reads the digit.**  When the
sieve produced a final state, the program of Algorithm 3 step 3 reads the
hidden shift modulo `r`: the read-out cannot fail on a prime radix. -/
example : ∀ (r n : ℕ) [NeZero r] (_hr : 2 ≤ r) (_hn : 1 ≤ n) (_hrp : r.Prime)
    {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S] (f : DihedralReg (r ^ n) → S)
    (s : ZMod (r ^ n)) (_hf : DihedralReflectionHides (r ^ n) f s) (p : ℕ)
    (L : List (ZMod (r ^ n) × S))
    (_hrec : ∃ (k : ZMod (r ^ n)) (z : S),
      radixFinalRecordBy r n (fun rec : ZMod (r ^ n) × S => rec.1.val) L
        (radixSieveRun r (r ^ n) p (L.map fun rec => rec.1.val)) = some (k, z) ∧
      (fun b => dihedralRecordJoint (r ^ n) f ((k, b), z)) ≠ 0),
    radixRecoveryDecide f r n p L = some (s.val % r) := by
  intro r n instR hr hn hrp S instF instDec instAdd f s hf p L hrec
  exact radixRecoveryDecide_reads r n hr hn hrp f s hf p L hrec


/-- **The label law of the radix sieve is uniform.**  The label of one actual
record of the record experiment at a general positive modulus is distributed
exactly as the uniform law on `ZMod N`: every label carries mass `1/N`.  The
value is a law of the actual circuit, not an assumed uniformity. -/
example : ∀ (N : ℕ) [NeZero N] {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (f : DihedralReg N → S) (s : ZMod N) (_hf : DihedralReflectionHides N f s) (k : ZMod N),
    radixActualLabelLaw f k = ENNReal.ofReal (1 / (N : ℝ)) := by
  intro N instN S instF instDec instAdd f s hf k
  exact radixActualLabelLaw_uniform f s hf k

/-- **The final-state labels of the radix sieve.**  The labels of
`ZMod (r ^ n)` that pass the final-label test of Algorithm 3, step 3 are
exactly the `r - 1` labels `a · r^(n-1)` with `0 < a < r`. -/
example : ∀ (r n : ℕ) [NeZero r] (_hr : 2 ≤ r) (_hn : 1 ≤ n) (k : ℕ) (_hk : k < r ^ n),
    radixFinalTest r n k ↔ ∃ a : {a : ℕ // 0 < a ∧ a < r},
      k = radixFinalStateLabel r n a.val := by
  intro r n instR hr hn k hk
  exact radixFinalStateLabels_eq r n hr hn k hk

/-- **The number of final-state labels.**  Exactly `r - 1` labels of
`ZMod (r ^ n)` pass the final-label test — the states `|ψ_{a·N/r}⟩` for
`a = 1, …, r-1`. -/
example : ∀ (r n : ℕ) [NeZero r] (_hr : 2 ≤ r) (_hn : 1 ≤ n),
    (Finset.univ.filter (fun k : ZMod (r ^ n) => radixFinalTest r n k.val)).card = r - 1 := by
  intro r n instR hr hn
  exact radixFinalStateLabels_card r n hr hn

/-- **The final-state mass of one actual record.**  The mass of the event "the
label of the record is a final state of the radix sieve" is exactly
`(r - 1)/N`: the label law of the actual record experiment is uniform and
there are `r - 1` final-state labels.  The value is computed, not assumed. -/
example : ∀ (r n : ℕ) [NeZero r] (_hr : 2 ≤ r) (_hn : 1 ≤ n)
    {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (f : DihedralReg (r ^ n) → S) (s : ZMod (r ^ n))
    (_hf : DihedralReflectionHides (r ^ n) f s),
    (∑' k : ZMod (r ^ n), (radixActualLabelLaw f) k * massIndicator (radixFinalTest r n k.val))
      = ENNReal.ofReal (1 / ((r ^ n : ℕ) : ℝ)) * (r - 1 : ℕ) := by
  intro r n instR hr hn S instF instDec instAdd f s hf
  exact radixFinalState_mass r n hr hn f s hf

/-- **A concrete instance of the final-state count.**  At the radix `3` and
the order `9` exactly two labels pass the final-label test — the states
`|ψ_3⟩` and `|ψ_6⟩` the paper measures. -/
example : (Finset.univ.filter (fun k : ZMod (3 ^ 2) => radixFinalTest 3 2 k.val)).card = 2 := by
  have h := radixFinalStateLabels_card 3 2 (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h


end Tests.NonabelianSieveCompletionRegression
