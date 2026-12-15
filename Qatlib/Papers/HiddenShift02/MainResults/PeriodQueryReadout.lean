/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HiddenShift02.MainResults.AmplitudePreparation
public import Qatlib.Papers.HiddenShift02.MainResults.RingCharacter
public import Qatlib.Concepts.Search.Finding.WalkFind.UniformThree.HiddenSubgroupOracle

@[expose] public section

/-!
# Value-oracle preparation and period readout for hidden shifts

[VanDamHallgrenIp2006] use value queries to prepare shifted character amplitudes
before each Fourier stage of Algorithm 2. Here the value alphabet is encoded in
an additive response register with involutive translations. The measured support,
uncomputed response and query count follow from the actual oracle word. For the
known-modulus period stage, any frequency on the stated coprime support gives
the period by the paper's gcd decoder.

[Fixed source, pp. 7–8](https://arxiv.org/pdf/quant-ph/0211140v1#page=7).
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.HspRecovery.CyclicRecovery
open Qatlib.Papers.HiddenShift02.MainResults
open Qatlib.Concepts.WalshMoment.Forrelation

namespace Qatlib.Papers.HiddenShift02.MainResults

section Preparation

variable {I A : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [AddCommGroup A] [DecidableEq A]

/-- The output strings with a nonzero decoded character value. -/
def nonzeroResponse (decode : A → ℂ) : Finset (I × A) :=
  Finset.univ.filter fun p => decode p.2 ≠ 0

/-- The phase depends only on the returned value, with phase one on the discarded branch. -/
def responsePhase (decode : A → ℂ) : Matrix (I × A) (I × A) ℂ :=
  Matrix.diagonal fun p => if decode p.2 = 0 then 1 else decode p.2

/-- Query the value on a uniform input with the response in its zero state. -/
def queryUniformValue (value : I → A) : QState (I × A) :=
  Run (AddOracle value) [Step.query] (TensorState (Uniform I) (Ket 0))

/-- Apply the known phase and uncompute the value on the successful branch. -/
def prepareNonzeroValue (value : I → A) (decode : A → ℂ) : QState (I × A) :=
  Run (AddOracle value) [Step.gate (responsePhase decode), Step.query]
    (Collapse (queryUniformValue value) (nonzeroResponse decode))

/-- Before conditional rescaling, the prepared vector contains exactly the signed
uniform amplitudes, and the response register has been cleared. -/
theorem prepare_nonzero_value_apply (value : I → A) (decode : A → ℂ)
    (hinv : ∀ a : A, a + a = 0) (x : I) (a : A) :
    prepareNonzeroValue value decode (x, a) = if a = 0 then
      (Real.sqrt (Fintype.card I) : ℂ)⁻¹ * decode (value x) else 0 := by
  classical
  have hclear : a - value x - value x = a := by
    rw [sub_sub, hinv, sub_zero]
  have hzero : (0 : A) - value x = value x := by
    rw [zero_sub]
    exact neg_eq_of_add_eq_zero_left (hinv (value x))
  unfold prepareNonzeroValue queryUniformValue responsePhase
  simp only [run_gate, run_query, run_nil, applyGate_addOracle, applyGate_diagonal,
    collapse_apply, hclear]
  by_cases ha : a = 0
  · subst a
    by_cases hv : decode (value x) = 0 <;>
      simp [hzero, nonzeroResponse, TensorState, Uniform, Ket, hv, mul_comm]
  · simp [TensorState, Ket, ha]

/-- The nonzero measurement has the same mass as the corresponding support event
on the input index. Each input has exactly one response after the value query. -/
theorem nonzero_value_event_probability (value : I → A) (decode : A → ℂ) :
    MeasureProb (queryUniformValue value) (nonzeroResponse decode) =
      MeasureProb (Uniform I) (Finset.univ.filter (fun x => decode (value x) ≠ 0)) := by
  classical
  unfold MeasureProb nonzeroResponse queryUniformValue
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (value x)]
  · simp [BornProb, run_addOracle_zero_apply]
  · intro a _ ha
    simp [BornProb, run_addOracle_zero_apply, ha]
  · simp

/-- The exact preparation promised by Lemma 1, including both queries and the
single known phase macro. The postselection mass is the source support fraction. -/
theorem actual_value_oracle_preparation (value : I → A) (decode : A → ℂ)
    (hinv : ∀ a : A, a + a = 0) (hI : 0 < Fintype.card I)
    (hunit : ∀ x, decode (value x) ≠ 0 → ‖decode (value x)‖ = 1)
    (hne : ∃ x, decode (value x) ≠ 0) :
    MeasureProb (queryUniformValue value) (nonzeroResponse decode) =
      AmplitudePreparation.supportProb (decode ∘ value) ∧
    Normalized (AmplitudePreparation.amplitudeState (decode ∘ value)) ∧
    (∀ x a, prepareNonzeroValue value decode (x, a) = if a = 0 then
      (Real.sqrt (Fintype.card I) : ℂ)⁻¹ * decode (value x) else 0) ∧
    QueryCount (AmplitudePreparation.lemma1Circuit (responsePhase decode : Matrix (I × A) _ ℂ)) =
      2 ∧ GateCount (AmplitudePreparation.lemma1Circuit
        (responsePhase decode : Matrix (I × A) _ ℂ)) = 1 := by
  refine ⟨?_, AmplitudePreparation.amplitudeState_normalized _ hunit hne,
    prepare_nonzero_value_apply value decode hinv, rfl, rfl⟩
  rw [nonzero_value_event_probability]
  exact AmplitudePreparation.prep_success_prob (decode ∘ value) hI

end Preparation

/-- The known-modulus period decoder used after the first Fourier measurement. -/
def decodeCharacterPeriod (modulus frequency : ℕ) : ℕ :=
  modulus / modulus.gcd frequency

/-- Every supported frequency from Algorithm 2 step 1(c) decodes to the same period. -/
theorem decode_character_period_of_coprime_frequency {period stride y : ℕ}
    (hstride : 0 < stride) (hy : Nat.Coprime y period) :
    decodeCharacterPeriod (stride * period) (stride * y) = period := by
  unfold decodeCharacterPeriod
  rw [Nat.gcd_mul_left, Nat.gcd_comm period y, hy.gcd_eq_one, mul_one, Nat.mul_div_cancel_left _ hstride]

/-- Every outcome of the normalized first Fourier readout yields the true period, provided
its support is the source's coprime frequencies. -/
theorem character_period_readout_certain {period stride : ℕ} (hstride : 0 < stride)
    (state : QState (Fin (stride * period))) (hnorm : Normalized state)
    (hsupport : ∀ k, state k ≠ 0 → ∃ y : ℕ, Nat.Coprime y period ∧ k.val = stride * y) :
    MeasureProb state (Finset.univ.filter fun k =>
      decodeCharacterPeriod (stride * period) k.val = period) = 1 := by
  rw [← measureProb_univ hnorm]
  unfold MeasureProb
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : state k = 0
  · simp [BornProb, h]
  · obtain ⟨y, hcoprime, hy⟩ := hsupport k h
    rw [hy, decode_character_period_of_coprime_frequency hstride hcoprime, ite_eq_left rfl]

/-- The composed success probability for known modulus, with two actual value-oracle
measurements. The first Fourier state is supplied with its coprime support and the reduced
character has the source's unit Fourier phase. -/
theorem known_modulus_character_readout {stride period : ℕ} (hstride : 0 < stride)
    [NeZero period] [NeZero (stride * period)]
    {A B : Type} [Fintype A] [AddCommGroup A] [DecidableEq A]
    [Fintype B] [AddCommGroup B] [DecidableEq B]
    (valueN : ZMod (stride * period) → A) (valueP : ZMod period → B)
    (decodeN : A → ℂ) (decodeP : B → ℂ)
    (χ : MulChar (ZMod (stride * period)) ℂ) (χ' : MulChar (ZMod period) ℂ)
    (s : ZMod (stride * period)) (s' : ZMod period)
    (hn : ∀ x, decodeN (valueN x) = χ (x + s))
    (hp : ∀ x, decodeP (valueP x) = χ' (x + s'))
    (state : QState (Fin (stride * period))) (hnorm : Normalized state)
    (hsupport : ∀ k, state k ≠ 0 → ∃ y : ℕ, Nat.Coprime y period ∧ k.val = stride * y)
    (ψ' : AddChar (ZMod period) ℂ) (hψ' : ‖fourier χ' ψ'‖ = 1) :
    MeasureProb (queryUniformValue valueN) (nonzeroResponse decodeN) *
        MeasureProb state (Finset.univ.filter fun k =>
          decodeCharacterPeriod (stride * period) k.val = period) *
        MeasureProb (queryUniformValue valueP) (nonzeroResponse decodeP) *
        ‖(Real.sqrt (Fintype.card (ZMod period)ˣ) : ℂ)⁻¹ *
          RingCharacter.algorithmAmplitude (ZMod period) χ' ψ' s' (-s')‖ ^ 2 =
      ((Nat.totient (stride * period) : ℝ) / (stride * period : ℕ)) *
        ((Nat.totient period : ℝ) / period) ^ 2 := by
  classical
  have hprep {m : ℕ} [NeZero m] {E : Type} [Fintype E] [AddCommGroup E] [DecidableEq E]
      (value : ZMod m → E) (decode : E → ℂ) (ξ : MulChar (ZMod m) ℂ) (shift : ZMod m)
      (h : ∀ x, decode (value x) = ξ (x + shift)) :
      MeasureProb (queryUniformValue value) (nonzeroResponse decode) =
        (Nat.totient m : ℝ) / m := by
    rw [nonzero_value_event_probability]
    simp only [h]
    rw [AmplitudePreparation.prep_success_prob _ Fintype.card_pos,
      AmplitudePreparation.supportProb, AmplitudePreparation.supportCard_eq_card_filter,
      RingCharacter.prep_probability, RingCharacter.unitFraction_zmod]
  rw [hprep valueN decodeN χ s hn, character_period_readout_certain hstride state hnorm hsupport,
    mul_one, hprep valueP decodeP χ' s' hp,
    RingCharacter.measurement_probability _ χ' ψ' s' Fintype.card_pos Fintype.card_pos hψ',
    RingCharacter.unitFraction_zmod, pow_two, mul_assoc]

/-- The two-stage known-modulus budget. Both preparation calls use the Lemma 1
value-oracle word. The first stage has one transform, and the recovery stage has
two transforms and one known character correction. -/
theorem two_stage_character_query_budget {I J : Type}
    (phaseI fourierI : Matrix I I ℂ) (phaseJ fourierJ correctionJ inverseJ : Matrix J J ℂ) :
    let periodWord := AmplitudePreparation.lemma1Circuit phaseI ++ [Step.gate fourierI]
    let shiftWord := AmplitudePreparation.lemma1Circuit phaseJ ++
      [Step.gate fourierJ, Step.gate correctionJ, Step.gate inverseJ]
    QueryCount periodWord = 2 ∧
      QueryCount periodWord + QueryCount shiftWord = 4 ∧
      GateCount periodWord + GateCount shiftWord = 6 := by
  exact ⟨rfl, rfl, rfl⟩

end Qatlib.Papers.HiddenShift02.MainResults
