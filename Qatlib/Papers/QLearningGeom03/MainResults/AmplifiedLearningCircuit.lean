/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Evolution.LchsSimulation.StaticLchs.PreparedAmplitudeAmplification
public import Qatlib.Concepts.Circuit.Words.QueryWordCore.QueryMachinery.Oracle
public import Qatlib.Papers.QLearningGeom03.MainResults.AmplitudeAmplification

@[expose] public section

/-!
# Amplified impatient learning with bit queries

[HunzikerEtAl2003], Theorem 4.1, amplifies a membership-query preparation using an
equivalence-query reflection about the unknown concept. Here the preparation is a fixed
input gate followed by a Boolean membership query and a fixed decoding unitary. The
answer bit remains in the minus state through the complete word. The sign convention
for the fixed reflection can change the global phase of the output, which leaves its
measurement probabilities unchanged.

The caller may choose a common initial success amplitude for the concept class. The word
depends on that amplitude and the fixed gates, with the oracles supplied at execution.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QLearningGeom03.MainResults

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.QLearningGeom03.MainResults (amplIters successProb amplified_success_prob
  amplified_query_bound)

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Input preparation, the membership phase, and the impatient-learning decoder in execution
order. A Boolean membership query implements the phase on an answer bit prepared in `Minus`. -/
def impatientPreparation (P S : Matrix I I ℂ) (f : I → Bool) : Matrix I I ℂ :=
  S * PhaseOracle f * P

/-- Expand a preparation instruction into fixed gates and one membership call. Data queries in
the generic word are the equivalence calls. Matrices in a prepared word act right to left. -/
def expandImpatientStep (P S : Matrix I I ℂ) : PreparedStep I → List (PreparedStep (I × Bool))
  | .gate G => [.gate (TensorGate G 1)]
  | .dataForward => [.dataForward]
  | .dataBackward => [.dataBackward]
  | .prepareForward =>
      [.gate (TensorGate S 1), .prepareForward, .gate (TensorGate P 1)]
  | .prepareBackward =>
      [.gate (TensorGate Pᴴ 1), .prepareBackward, .gate (TensorGate Sᴴ 1)]

/-- The amplified impatient-learning query word with a single Boolean answer bit. -/
def amplifiedLearningWord (P S : Matrix I I ℂ) (z : I) (m : ℕ) : List (PreparedStep (I × Bool)) :=
  (preparedAAWord z m).flatMap (expandImpatientStep P S)

omit [Fintype I] [DecidableEq I] in
/-- Expanding a word preserves its separate counts of equivalence and membership queries. -/
private theorem expand_impatient_counts (P S : Matrix I I ℂ) (cs : List (PreparedStep I)) :
    preparedDataQueries (cs.flatMap (expandImpatientStep P S)) = preparedDataQueries cs ∧
    preparedInputQueries (cs.flatMap (expandImpatientStep P S)) = preparedInputQueries cs := by
  induction cs with
  | nil => exact ⟨rfl, rfl⟩
  | cons c cs ih =>
      rw [List.flatMap_cons]
      obtain ⟨hData, hInput, _⟩ := preparedCounts_append (expandImpatientStep P S c)
        (cs.flatMap (expandImpatientStep P S))
      rw [hData, hInput, ih.1, ih.2]
      cases c <;> simp [expandImpatientStep, preparedDataQueries, preparedInputQueries, Nat.add_comm]

/-- Each expanded instruction preserves the answer bit and implements its abstract matrix
action on the data register. -/
private theorem expand_impatient_step_action (P S E : Matrix I I ℂ) (f : I → Bool)
    (c : PreparedStep I) (ψ : QState I) :
    ApplyGate (evaluatePrepared (TensorGate E 1) (BitOracleOn f) (expandImpatientStep P S c))
        (TensorState ψ Minus) =
      TensorState (ApplyGate (preparedInstruction E (impatientPreparation P S f) c) ψ) Minus := by
  have hbit : (BitOracleOn f)ᴴ = BitOracleOn f := by
    rw [BitOracleOn, permMatrix_conjTranspose (bitFlip_involutive f)]
  cases c <;> simp only [expandImpatientStep, evaluatePrepared, preparedInstruction,
    impatientPreparation, Matrix.mul_one, Matrix.conjTranspose_mul, tensorGate_conjTranspose,
    Matrix.conjTranspose_one, phaseOracle_conjTranspose, hbit, applyGate_mul,
    applyGate_tensorGate, applyGate_one, applyGate_bitOracleOn_tensorState_minus]

/-- The actual expanded word agrees with its effective data-register word on a minus answer
bit. The result holds for arbitrary intermediate data states. -/
theorem amplified_learning_word_action (P S E : Matrix I I ℂ) (f : I → Bool)
    (cs : List (PreparedStep I)) (ψ : QState I) :
    ApplyGate (evaluatePrepared (TensorGate E 1) (BitOracleOn f)
        (cs.flatMap (expandImpatientStep P S))) (TensorState ψ Minus) =
      TensorState (ApplyGate (evaluatePrepared E (impatientPreparation P S f) cs) ψ) Minus := by
  induction cs with
  | nil => simp [evaluatePrepared, applyGate_one]
  | cons c cs ih =>
      rw [List.flatMap_cons, evaluatePrepared_append, applyGate_mul, ih,
        expand_impatient_step_action, evaluatePrepared, applyGate_mul]

/-- The data-register state after the impatient-learning preparation has the expected
phase-oracle and decoder action on the uniform state when `P` prepares that state. -/
theorem impatient_preparation_uniform (P S : Matrix I I ℂ) (f : I → Bool) (z : I)
    (hP : ApplyGate P (Ket z) = Uniform I) :
    preparedAAState (impatientPreparation P S f) z =
      ApplyGate S (ApplyGate (PhaseOracle f) (Uniform I)) := by
  simp only [preparedAAState, impatientPreparation, applyGate_mul, hP]

/-- Perfect impatient-learning preparation requires zero amplification iterations. -/
theorem amplification_rounds_of_perfect_preparation : amplIters (Real.arcsin 1) = 0 := by
  have hround : Real.pi / (4 * (Real.pi / 2)) - 1 / 2 = 0 := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [Real.arcsin_one, amplIters, hround]
  simp

/-- For the known positive initial success amplitude `s`, the executed amplified word succeeds
with probability at least `max (1 - s²) s²`. The equivalence oracle is the phase reflection
marking the correct concept. There are exactly `2*m+1` membership calls and `m` equivalence
calls for `m = amplIters (arcsin s)`, with the sum bounded by `3(π/2+1)/(2s)`.
The probability-one case uses a single membership query. -/
theorem amplified_learning_success_and_queries (P S : Matrix I I ℂ) (f : I → Bool) (z c : I)
    (hP : P ∈ Matrix.unitaryGroup I ℂ) (hS : S ∈ Matrix.unitaryGroup I ℂ)
    (s : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1)
    (hprob : MeasureProb (preparedAAState (impatientPreparation P S f) z) {c} = s ^ 2) :
    let m := amplIters (Real.arcsin s)
    let w := amplifiedLearningWord P S z m
    max (1 - s ^ 2) (s ^ 2) ≤
      MeasureProb (ApplyGate (evaluatePrepared (TensorGate (preparedMark {c}) 1) (BitOracleOn f) w)
        (TensorState (Ket z) Minus)) ({c} ×ˢ (Finset.univ : Finset Bool)) ∧
    preparedInputQueries w = 2 * m + 1 ∧
    preparedDataQueries w = m ∧
    ((preparedInputQueries w + preparedDataQueries w : ℕ) : ℝ) ≤
      3 * (Real.pi / 2 + 1) / (2 * s) := by
  let θ := Real.arcsin s
  let m := amplIters θ
  let A := impatientPreparation P S f
  have hA : A ∈ Matrix.unitaryGroup I ℂ :=
    (Matrix.unitaryGroup I ℂ).mul_mem
      ((Matrix.unitaryGroup I ℂ).mul_mem hS (phaseOracle_unitary f)) hP
  have hθ : Real.sin θ = s := Real.sin_arcsin (by linarith) hs₁
  have hθ₀ : 0 < θ := Real.arcsin_pos.mpr hs
  have hθ₁ : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hword := prepared_aa_separate_access_word A z {c} m hA
  obtain ⟨hData, hInput⟩ := expand_impatient_counts P S (preparedAAWord z m)
  have hEnt : preparedDataQueries (amplifiedLearningWord P S z m) = m :=
    hData.trans hword.2.1
  have hMem : preparedInputQueries (amplifiedLearningWord P S z m) = 2 * m + 1 :=
    hInput.trans hword.2.2.1
  refine ⟨?_, hMem, hEnt, ?_⟩
  · rw [amplifiedLearningWord, amplified_learning_word_action, measureProb_tensorState_left
      normalized_minus, hword.2.2.2.2.2]
    rcases lt_or_eq_of_le hs₁ with hlt | heq
    · have hθlt : θ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hlt
      rw [prepared_aa_born_success A z {c} θ m hA hθ₀ hθlt (by rwa [hθ])]
      simpa only [successProb, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
        amplified_success_prob hs hs₁ hθ hθ₀ hθ₁
    · have hzero : m = 0 := by
        change amplIters (Real.arcsin s) = 0
        rw [heq, amplification_rounds_of_perfect_preparation]
      rw [hzero, preparedAACircuit, RepeatCircuit, List.append_nil, run_gate, run_nil]
      change max (1 - s ^ 2) (s ^ 2) ≤ MeasureProb (preparedAAState A z) {c}
      rw [hprob, heq]
      norm_num
  · rw [hMem, hEnt]
    have hcost := amplified_query_bound hs hs₁ hθ hθ₀ hθ₁
    change 2 * (m : ℝ) + 1 ≤ (Real.pi / 2 + 1) / s at hcost
    have hhalf : 3 * (Real.pi / 2 + 1) / (2 * s) = (3 / 2) * ((Real.pi / 2 + 1) / s) := by
      ring
    rw [hhalf]
    push_cast
    linarith

end Qatlib.Papers.QLearningGeom03.MainResults
