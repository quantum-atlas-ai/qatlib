/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Defs
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Norm

@[expose] public section

/-!
# Quantum example access and classical readout

The coherent encoding of a finite law has the nonnegative square root of each mass
as its amplitude. For labeled examples this is the law of an input and its label.
Computational-basis measurement or complete dephasing recovers the classical law.
Independent copies are tensor products, including the zero-copy scalar state.
The PAC and testing contracts below apply to estimators that consume the measured
records. An estimator using coherent collective measurements may have a different law.
-/

namespace Qatlib.Concepts.LearningQuery.QuantumSampleAccess

open scoped BigOperators
open Qatlib.Foundations.PureStateMath
  (QState Ket BornProb Normalized ApplyGate Uniform bornProb_nonneg bornProb_sum_eq_one normalized_uniform)
open Qatlib.Foundations.PPTMatrix.OperatorCones (pureState)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)

variable {X Y Z : Type*}

/-- The classical law of a random input together with its deterministic label. -/
noncomputable def classicalExamples [Fintype X] [Fintype Y] [DecidableEq Y]
    (d : FinDist X) (label : X → Y) : FinDist (X × Y) where
  prob p := if p.2 = label p.1 then d.prob p.1 else 0
  nonneg p := by split <;> first | exact d.nonneg _ | exact le_rfl
  sum_one := by
    calc
      (∑ p : X × Y, if p.2 = label p.1 then d.prob p.1 else 0) =
          ∑ x : X, ∑ y : Y, if y = label x then d.prob x else 0 :=
        Fintype.sum_prod_type' (fun x y => if y = label x then d.prob x else 0)
      _ = 1 := by simp [d.sum_one]

/-- The classical law obtained by measuring the normalized uniform input state. -/
noncomputable def uniformInput (X : Type*) [Fintype X] [Nonempty X] : FinDist X where
  prob := BornProb (Uniform X)
  nonneg := bornProb_nonneg _
  sum_one := bornProb_sum_eq_one (normalized_uniform Fintype.card_pos)

/-- Each input has reciprocal-cardinality mass under the uniform law. -/
theorem uniform_input_prob [Fintype X] [Nonempty X] (x : X) :
    (uniformInput X).prob x = (Fintype.card X : ℝ)⁻¹ := by
  change ‖((Real.sqrt (Fintype.card X) : ℂ))⁻¹‖ ^ 2 = _
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- The uniform labeled example law on a nonempty finite input domain. -/
noncomputable def uniformExamples [Fintype X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    (label : X → Y) : FinDist (X × Y) :=
  classicalExamples (uniformInput X) label

/-- Coherent access to a finite law assigns its real square-root amplitudes to the basis. -/
noncomputable def sampleState [Fintype Z] (d : FinDist Z) : QState Z :=
  fun z => (Real.sqrt (d.prob z) : ℂ)

/-- A labeled quantum sample coherently couples an input to its label. -/
noncomputable def quantumExample [Fintype X] [Fintype Y] [DecidableEq Y]
    (d : FinDist X) (label : X → Y) : QState (X × Y) :=
  sampleState (classicalExamples d label)

/-- A quantum sample has Born mass equal to the corresponding classical mass. -/
theorem born_prob_sample [Fintype Z] (d : FinDist Z) (z : Z) :
    BornProb (sampleState d) z = d.prob z := by
  rw [BornProb, sampleState, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (d.nonneg z)]

/-- The square-root amplitude state is normalized for every finite probability law. -/
theorem sample_state_normalized [Fintype Z] (d : FinDist Z) : Normalized (sampleState d) := by
  change (∑ z, BornProb (sampleState d) z) = 1
  simpa only [born_prob_sample] using d.sum_one

/-- A preparation oracle is a unitary that sends the specified start state to the coherent sample. -/
def PreparesSample [Fintype Z] [DecidableEq Z]
    (d : FinDist Z) (U : Matrix Z Z ℂ) (start : Z) : Prop :=
  U ∈ Matrix.unitaryGroup Z ℂ ∧ ApplyGate U (Ket start) = sampleState d

/-- Measuring the output of any such preparation recovers the classical law. -/
theorem sample_oracle_readout [Fintype Z] [DecidableEq Z]
    (d : FinDist Z) (U : Matrix Z Z ℂ) (start z : Z) (h : PreparesSample d U start) :
    BornProb (ApplyGate U (Ket start)) z = d.prob z := by
  rw [h.2, born_prob_sample]

/-- Complete computational-basis dephasing keeps exactly the diagonal of an operator. -/
def computationalDephase [DecidableEq Z] (ρ : Matrix Z Z ℂ) : Matrix Z Z ℂ :=
  Matrix.diagonal fun z => ρ z z

/-- The dephased pure sample equals the classical mixture of its basis outcomes. -/
theorem dephased_sample_eq [Fintype Z] [DecidableEq Z] (d : FinDist Z) :
    computationalDephase (pureState (sampleState d)) =
      Matrix.diagonal (fun z => (d.prob z : ℂ)) := by
  unfold computationalDephase
  congr 1
  funext z
  have hs := Real.mul_self_sqrt (d.nonneg z)
  simp [pureState, Matrix.vecMulVec_apply, sampleState, ← Complex.ofReal_mul, hs]

/-- Independent copies of a coherent sample have tensor-product amplitudes. -/
noncomputable def sampleRecord [Fintype Z] (d : FinDist Z) (rounds : ℕ) :
    QState (Fin rounds → Z) :=
  fun record => ∏ i, sampleState d (record i)

/-- Measuring the tensor product gives exactly the independent classical product law. -/
theorem born_prob_record [Fintype Z] (d : FinDist Z) {rounds : ℕ}
    (record : Fin rounds → Z) : BornProb (sampleRecord d rounds) record = d.probOf record := by
  rw [BornProb, sampleRecord, Complex.norm_prod, ← Finset.prod_pow, FinDist.probOf]
  exact Finset.prod_congr rfl (fun i _ => born_prob_sample d (record i))

/-- The tensor-product sample is normalized at every finite copy count. -/
theorem sample_record_normalized [Fintype Z] (d : FinDist Z) (rounds : ℕ) :
    Normalized (sampleRecord d rounds) := by
  change (∑ record, BornProb (sampleRecord d rounds) record) = 1
  simpa only [born_prob_record] using d.sum_probOf rounds

/-- The mass of an event after computational-basis measurement of a sample record. -/
noncomputable def measuredEvent [Fintype Z] (d : FinDist Z) {rounds : ℕ}
    (event : (Fin rounds → Z) → Prop) [DecidablePred event] : ℝ :=
  ∑ record ∈ Finset.univ.filter event, BornProb (sampleRecord d rounds) record

/-- Classical and quantum basis readout agree on each decidable event of sample records. -/
theorem measured_event_eq [Fintype Z] (d : FinDist Z) {rounds : ℕ}
    (event : (Fin rounds → Z) → Prop) [DecidablePred event] :
    measuredEvent d event = d.probEvent event := by
  simp only [measuredEvent, FinDist.probEvent, born_prob_record]

/-- The distributional classification error of a proposed label function. -/
noncomputable def classificationError [Fintype X] [DecidableEq Y]
    (d : FinDist X) (label hypothesis : X → Y) : ℝ :=
  ∑ x, if hypothesis x = label x then 0 else d.prob x

/-- The PAC budget bounds the probability of returning a hypothesis with error above epsilon. -/
noncomputable def PacBudget [Fintype X] [Fintype Y] [DecidableEq Y] {rounds : ℕ}
    (d : FinDist X) (label : X → Y) (learn : (Fin rounds → X × Y) → X → Y)
    (epsilon delta : ℝ) : Prop := by
  classical
  exact measuredEvent (classicalExamples d label)
    (fun record => epsilon < classificationError d label (learn record)) ≤ delta

/-- A learner using only the measured records has the same PAC failure budget on classical samples. -/
theorem pac_budget_iff_classical [Fintype X] [Fintype Y] [DecidableEq Y] {rounds : ℕ}
    (d : FinDist X) (label : X → Y) (learn : (Fin rounds → X × Y) → X → Y)
    (epsilon delta : ℝ) :
    letI := Classical.propDecidable
    PacBudget d label learn epsilon delta ↔
      (classicalExamples d label).probEvent
        (fun record => epsilon < classificationError d label (learn record)) ≤ delta := by
  classical
  simp only [PacBudget, measured_event_eq]

/-- The property-testing budget bounds rejection on a yes law and acceptance on a no law. -/
noncomputable def TestBudget [Fintype Z] {rounds : ℕ} (yes no : FinDist Z)
    (accept : (Fin rounds → Z) → Bool) (completenessError soundnessError : ℝ) : Prop :=
  measuredEvent yes (fun record => accept record = false) ≤ completenessError ∧
    measuredEvent no (fun record => accept record = true) ≤ soundnessError

/-- Both property-testing guarantees transfer exactly under computational-basis readout. -/
theorem test_budget_iff_classical [Fintype Z] {rounds : ℕ} (yes no : FinDist Z)
    (accept : (Fin rounds → Z) → Bool) (completenessError soundnessError : ℝ) :
    TestBudget yes no accept completenessError soundnessError ↔
      yes.probEvent (fun record => accept record = false) ≤ completenessError ∧
      no.probEvent (fun record => accept record = true) ≤ soundnessError := by
  simp only [TestBudget, measured_event_eq]

end Qatlib.Concepts.LearningQuery.QuantumSampleAccess
