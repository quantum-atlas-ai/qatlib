/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SimplexDec98.MainResults.Code
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit
import Qatlib.Foundations.Information.States.PureStateMath.Tensor
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fourier sampling for a noisy simplex word

The circuit implements [BargZhou1998], Proposition 2.1 and §3, Steps 1–7.
One phase query produces a sample with probability equal to the square of the
normalized signed correlation. Compute, sign and uncompute use two value queries
and restore the answer qubit to zero. A received word within a strict quarter of
the extended block length gives the true message the largest sampling probability.

[Author copy](https://user.eng.umd.edu/~abarg/reprints/rm1dq.pdf)
-/

namespace Qatlib.Papers.SimplexDec98.MainResults

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped BigOperators

/-- The extended block length, interpreted as a real count for probability formulas. -/
noncomputable def blockLength (m : ℕ) : ℝ := Fintype.card (BinaryVector m)

/-- The extended block length is positive, including at dimension zero. -/
theorem block_length_pos (m : ℕ) : 0 < blockLength m := Nat.cast_pos.mpr Fintype.card_pos

/-- The block length is the number of assignments to the message coordinates. -/
theorem block_length_eq_pow (m : ℕ) : blockLength m = 2 ^ m := by
  simp [blockLength, Fintype.card_pi, ZMod.card, Nat.cast_pow]

/-- Normalize a Walsh column to unit norm. -/
noncomputable def walshScale (m : ℕ) : ℝ := (Real.sqrt (blockLength m))⁻¹

/-- The real Walsh normalization is nonnegative. -/
theorem walsh_scale_nonneg (m : ℕ) : 0 ≤ walshScale m :=
  inv_nonneg.mpr (Real.sqrt_nonneg _)

/-- Two Walsh normalizations multiply to the inverse block length. -/
theorem walsh_scale_sq (m : ℕ) : walshScale m ^ 2 = (blockLength m)⁻¹ := by
  rw [walshScale, inv_pow, Real.sq_sqrt (block_length_pos m).le]

/-- Uniform superposition on the possible column labels. -/
noncomputable def uniformInput (m : ℕ) : QState (BinaryVector m) := fun _ => walshScale m

/-- Preparing the uniform superposition uses a normalized state. -/
theorem uniform_input_normalized (m : ℕ) : Normalized (uniformInput m) := by
  simp only [Normalized, uniformInput, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (walsh_scale_nonneg m), walsh_scale_sq, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  change blockLength m * (blockLength m)⁻¹ = 1
  exact mul_inv_cancel₀ (block_length_pos m).ne'

/-- The normalized Walsh matrix formed from the binary bilinear pairing. -/
noncomputable def walshMatrix (m : ℕ) : Matrix (BinaryVector m) (BinaryVector m) ℂ :=
  fun u v => (walshScale m * bitSign (dot u v) : ℝ)

/-- The Walsh matrix is unitary by exact character orthogonality. -/
theorem walsh_matrix_unitary (m : ℕ) :
    walshMatrix m ∈ Matrix.unitaryGroup (BinaryVector m) ℂ := by
  classical
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext u w
  have h (v : BinaryVector m) :
      walshMatrix m u v * (walshMatrix m).conjTranspose v w =
        ↑(walshScale m ^ 2 * (bitSign (dot u v) * bitSign (dot w v))) := by
    rw [Matrix.conjTranspose_apply]
    change (↑(walshScale m * bitSign (dot u v)) : ℂ) *
      star (↑(walshScale m * bitSign (dot w v)) : ℂ) = _
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_inj]
    ring
  rw [Matrix.mul_apply]
  simp only [h, ← Complex.ofReal_sum, ← Finset.mul_sum, walsh_row_orthogonal, Matrix.one_apply]
  by_cases he : u = w
  · simp only [he, ite_true, walsh_scale_sq]
    change ↑((blockLength m)⁻¹ * blockLength m) = (1 : ℂ)
    rw [inv_mul_cancel₀ (block_length_pos m).ne', Complex.ofReal_one]
  · simp [he]

/-- The received word's phase oracle marks each column by the sign of its symbol. -/
noncomputable def phaseOracle {m : ℕ} (r : Word m) : Matrix (BinaryVector m) (BinaryVector m) ℂ :=
  Matrix.diagonal fun v => (bitSign (r v) : ℂ)

/-- Applying a diagonal gate multiplies each amplitude by its corresponding entry. -/
private theorem apply_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (d : I → ℂ) (ψ : QState I) (i : I) :
    ApplyGate (Matrix.diagonal d) ψ i = d i * ψ i :=
  Matrix.mulVec_diagonal d ψ i

/-- The phase query multiplies the amplitude by the sign of the addressed symbol. -/
theorem phase_oracle_apply {m : ℕ} (r : Word m) (ψ : QState (BinaryVector m))
    (v : BinaryVector m) :
    ApplyGate (phaseOracle r) ψ v = (bitSign (r v) : ℂ) * ψ v :=
  apply_diagonal _ _ _

/-- Phase access to the received word is unitary. -/
theorem phase_oracle_unitary {m : ℕ} (r : Word m) :
    phaseOracle r ∈ Matrix.unitaryGroup (BinaryVector m) ℂ := by
  apply diagonal_mem_unitaryGroup
  intro v
  simp [Real.norm_eq_abs, abs_bit_sign]

/-- One trial uses a single phase query and then applies Walsh readout. -/
noncomputable def samplingCircuit (m : ℕ) : Circuit (BinaryVector m) := [.query, .gate (walshMatrix m)]

/-- The signed Walsh amplitude predicted by the Hamming distance to a codeword. -/
noncomputable def amplitude {m : ℕ} (r : Word m) (u : BinaryVector m) : ℝ :=
  (blockLength m - 2 * hammingDist r (encode u)) / blockLength m

/-- The weighted probability of measuring a particular message at the end of one trial. -/
noncomputable def sampleProbability {m : ℕ} (r : Word m) (u : BinaryVector m) : ℝ :=
  BornProb (Run (phaseOracle r) (samplingCircuit m) (uniformInput m)) u

/-- The executed circuit realizes the normalized distance correlation. -/
theorem sampling_amplitude {m : ℕ} (r : Word m) (u : BinaryVector m) :
    Run (phaseOracle r) (samplingCircuit m) (uniformInput m) u = (amplitude r u : ℂ) := by
  change (∑ v, walshMatrix m u v * ApplyGate (phaseOracle r) (uniformInput m) v) = _
  simp only [phase_oracle_apply, walshMatrix, uniformInput]
  calc
    _ = ↑(walshScale m ^ 2 * ∑ v, bitSign (r v) * bitSign (encode u v)) := by
      rw [Finset.mul_sum, Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro v _
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, encode]
      ring
    _ = _ := by
      rw [walsh_scale_sq, sum_sign_eq_hamming, amplitude, blockLength, div_eq_inv_mul]

/-- The Born probability is the squared normalized Walsh coefficient. -/
theorem sample_probability_eq {m : ℕ} (r : Word m) (u : BinaryVector m) :
    sampleProbability r u = amplitude r u ^ 2 := by
  rw [sampleProbability, BornProb, sampling_amplitude, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]

/-- The sampling probabilities sum to one. -/
theorem sum_sample_probability {m : ℕ} (r : Word m) :
    (∑ u, sampleProbability r u) = 1 := by
  have hphase := normalized_applyGate (phase_oracle_unitary r) (uniform_input_normalized m)
  have hout := normalized_applyGate (walsh_matrix_unitary m) hphase
  simpa only [sampleProbability, samplingCircuit, Run, BornProb, Normalized] using hout

/-- Adding the received symbol to the answer bit is an involution. -/
def valueStep {m : ℕ} (r : Word m) (p : BinaryVector m × Bit) : BinaryVector m × Bit :=
  (p.1, p.2 + r p.1)

/-- The query is its own inverse over the binary answer alphabet. -/
theorem value_step_involutive {m : ℕ} (r : Word m) : Function.Involutive (valueStep r) := by
  rintro ⟨v, b⟩
  simp [valueStep, add_assoc, bit_add_self]

/-- Embed the first-register state into the zero subspace of the answer register. -/
noncomputable def withZero {m : ℕ} (ψ : QState (BinaryVector m)) :
    QState (BinaryVector m × Bit) := fun p => if p.2 = 0 then ψ p.1 else 0

/-- Compute the symbol, change the sign on the answer bit, then uncompute. -/
noncomputable def valuePhaseCircuit (m : ℕ) : Circuit (BinaryVector m × Bit) :=
  [.query, .gate (Matrix.diagonal fun p => (bitSign p.2 : ℂ)), .query]

/-- Two calls to the value oracle implement the phase query with a clean answer bit. -/
theorem value_phase_run {m : ℕ} (r : Word m) (ψ : QState (BinaryVector m)) :
    Run (permMatrix (valueStep r)) (valuePhaseCircuit m) (withZero ψ) =
      withZero (ApplyGate (phaseOracle r) ψ) := by
  funext p
  rcases p with ⟨v, b⟩
  simp only [valuePhaseCircuit, Run, applyGate_permMatrix (value_step_involutive r),
    apply_diagonal, phase_oracle_apply, valueStep, withZero, add_assoc, bit_add_self, add_zero]
  by_cases h : b = 0
  · subst b
    simp [mul_comm]
  · simp [h]

/-- The initial register has all of its amplitude on the zero message. -/
noncomputable def zeroInput (m : ℕ) : QState (BinaryVector m) :=
  fun u => if u = 0 then 1 else 0

/-- The first Walsh transform prepares the uniform input from the zero message. -/
theorem walsh_prepares_uniform (m : ℕ) :
    ApplyGate (walshMatrix m) (zeroInput m) = uniformInput m := by
  funext u
  simp [ApplyGate, Matrix.mulVec, dotProduct, zeroInput, walshMatrix, uniformInput, dot, bitSign]

/-- The value-query trial applies Walsh preparation, compute-sign-uncompute,
and Walsh readout, with Walsh acting on the first register. -/
noncomputable def valueSamplingCircuit (m : ℕ) : Circuit (BinaryVector m × Bit) :=
  (.gate (TensorGate (walshMatrix m) 1) :: valuePhaseCircuit m) ++
    [.gate (TensorGate (walshMatrix m) 1)]

/-- A first-register gate on a two-register state preserves the clean answer bit. -/
private theorem tensor_gate_with_zero {m : ℕ} (U : Matrix (BinaryVector m) (BinaryVector m) ℂ)
    (ψ : QState (BinaryVector m)) :
    ApplyGate (TensorGate U (1 : Matrix Bit Bit ℂ)) (withZero ψ) =
      withZero (ApplyGate U ψ) := by
  let zeroAnswer : QState Bit := fun b => if b = 0 then 1 else 0
  have he (ϕ : QState (BinaryVector m)) : withZero ϕ = TensorState ϕ zeroAnswer := by
    funext p
    by_cases h : p.2 = 0 <;> simp [withZero, TensorState, zeroAnswer, h]
  rw [he, applyGate_tensorGate, applyGate_one, ← he]

/-- The value-query sampling word has the same output amplitudes as the
phase-query word and leaves the answer bit at zero. -/
theorem value_sampling_run {m : ℕ} (r : Word m) :
    Run (permMatrix (valueStep r)) (valueSamplingCircuit m) (withZero (zeroInput m)) =
      withZero (Run (phaseOracle r) (samplingCircuit m) (uniformInput m)) := by
  rw [valueSamplingCircuit, run_append]
  let W := TensorGate (walshMatrix m) (1 : Matrix Bit Bit ℂ)
  change ApplyGate W (Run (permMatrix (valueStep r)) (valuePhaseCircuit m)
    (ApplyGate W (withZero (zeroInput m)))) = _
  dsimp only [W]
  rw [tensor_gate_with_zero, walsh_prepares_uniform, value_phase_run, tensor_gate_with_zero]
  rfl

/-- Born probabilities on the clean answer subspace are exactly the single-trial law. -/
theorem value_sampling_probability {m : ℕ} (r : Word m) (u : BinaryVector m) :
    BornProb (Run (permMatrix (valueStep r)) (valueSamplingCircuit m) (withZero (zeroInput m)))
      (u, 0) = sampleProbability r u := by
  simp [value_sampling_run, BornProb, withZero, sampleProbability]

/-- The fresh trial words charge one phase query or two value queries.
The value word has one explicit sign gate and two full-register Walsh gates. -/
theorem sampling_word_counts (m t : ℕ) :
    ((List.replicate t (samplingCircuit m)).map QueryCount).sum = t ∧
      ((List.replicate t (valueSamplingCircuit m)).map QueryCount).sum = 2 * t ∧
      ((List.replicate t (valueSamplingCircuit m)).map GateCount).sum = 3 * t := by
  simp [samplingCircuit, valueSamplingCircuit, valuePhaseCircuit, QueryCount, GateCount, Nat.mul_comm]

/-- Applying the trial `t` times uses `t` phase queries on fresh registers. Replacing
each phase call by its clean implementation uses `2t` value queries. -/
theorem repeated_query_counts (m t : ℕ) :
    ((List.replicate t (samplingCircuit m)).map QueryCount).sum = t ∧
      ((List.replicate t (valuePhaseCircuit m)).map QueryCount).sum = 2 * t := by
  simp [samplingCircuit, valuePhaseCircuit, QueryCount, Nat.mul_comm]

/-- At a quarter of the length or below, the target is sampled with probability at
least one quarter. -/
theorem sample_probability_at_radius {m : ℕ} (r : Word m) (u : BinaryVector m)
    (hr : 4 * (hammingDist r (encode u) : ℝ) ≤ blockLength m) :
    1 / 4 ≤ sampleProbability r u := by
  rw [sample_probability_eq]
  have ha : 1 / 2 ≤ amplitude r u := by
    apply (le_div_iff₀ (block_length_pos m)).2
    linarith
  nlinarith

/-- A strict margin below one quarter gives a uniform probability gap of at least
`16θ²` against every competing message. -/
theorem sample_probability_gap {m : ℕ} (r : Word m) {u v : BinaryVector m} (huv : u ≠ v)
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hr : (hammingDist r (encode u) : ℝ) ≤ blockLength m * (1 / 4 - θ)) :
    16 * θ ^ 2 ≤ sampleProbability r u - sampleProbability r v := by
  have hdist : (2 : ℝ) * hammingDist (encode u) (encode v) = blockLength m := by
    unfold blockLength
    exact_mod_cast twice_codeword_distance huv
  have hlo : (hammingDist (encode u) (encode v) : ℝ) ≤
      (hammingDist r (encode u) : ℝ) + hammingDist r (encode v) := by
    exact_mod_cast hammingDist_triangle_left (encode u) (encode v) r
  have hhi : (hammingDist r (encode v) : ℝ) ≤
      (hammingDist r (encode u) : ℝ) + hammingDist (encode u) (encode v) := by
    exact_mod_cast hammingDist_triangle r (encode u) (encode v)
  let d : ℝ := hammingDist r (encode u)
  let e : ℝ := hammingDist r (encode v)
  let q := blockLength m
  have hq : 0 < q := block_length_pos m
  have hfirst : 2 * θ ≤ (e - d) / q := by
    apply (le_div_iff₀ hq).2
    dsimp [d, e, q]
    linarith
  have hsecond : 2 * θ ≤ (q - d - e) / q := by
    apply (le_div_iff₀ hq).2
    dsimp [d, e, q]
    linarith
  rw [sample_probability_eq, sample_probability_eq]
  change 16 * θ ^ 2 ≤ ((q - 2 * d) / q) ^ 2 - ((q - 2 * e) / q) ^ 2
  calc
    _ = 4 * ((2 * θ) * (2 * θ)) := by ring
    _ ≤ 4 * (((e - d) / q) * ((q - d - e) / q)) := by
      have hn : 0 ≤ 2 * θ := by positivity
      exact mul_le_mul_of_nonneg_left (mul_le_mul hfirst hsecond hn (hn.trans hfirst)) (by norm_num)
    _ = _ := by ring

/-- The two distance margins of [BargZhou1998], Equations (1) and (2), hold
for the same transmitted codeword. The second margin compares against complements. -/
def HasDecodingMargins {m : ℕ} (r : Word m) (u : BinaryVector m) (θ : ℝ) : Prop :=
  ∀ v : BinaryVector m, u ≠ v →
    (hammingDist r (encode u) : ℝ) + θ * blockLength m ≤ hammingDist r (encode v) ∧
    (hammingDist r (encode u) : ℝ) + hammingDist r (encode v) ≤ (1 - θ) * blockLength m

/-- The two promise inequalities imply the Walsh probability gap in Equation (7). -/
theorem sample_probability_gap_of_margins {m : ℕ} {r : Word m} {u v : BinaryVector m}
    {θ : ℝ} (hθ : 0 ≤ θ) (h : HasDecodingMargins r u θ) (huv : u ≠ v) :
    4 * θ ^ 2 ≤ sampleProbability r u - sampleProbability r v := by
  let d : ℝ := hammingDist r (encode u)
  let e : ℝ := hammingDist r (encode v)
  let n := blockLength m
  have hn : 0 < n := block_length_pos m
  obtain ⟨hD, hE⟩ := h v huv
  have h₁ : θ ≤ (e - d) / n := (le_div_iff₀ hn).2 (by dsimp [d, e, n]; linarith)
  have h₂ : θ ≤ (n - d - e) / n := (le_div_iff₀ hn).2 (by dsimp [d, e, n]; linarith)
  rw [sample_probability_eq, sample_probability_eq]
  change 4 * θ ^ 2 ≤ ((n - 2 * d) / n) ^ 2 - ((n - 2 * e) / n) ^ 2
  calc
    _ = 4 * (θ * θ) := by ring
    _ ≤ 4 * (((e - d) / n) * ((n - d - e) / n)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ hθ (hθ.trans h₁)) (by norm_num)
    _ = _ := by ring

/-- A clean codeword satisfies both promised margins for `0 < θ ≤ 1/2`,
yet its distance to every distinct codeword violates the printed Equation (5). -/
theorem equation_five_counterexample {m : ℕ} {u v : BinaryVector m} (huv : u ≠ v)
    {θ : ℝ} (hθ : 0 < θ) (hhalf : θ ≤ 1 / 2) :
    HasDecodingMargins (encode u) u θ ∧
      (hammingDist (encode u) (encode v) : ℝ) < blockLength m * (1 / 2 + θ / 2) := by
  have half_distance (w : BinaryVector m) (huw : u ≠ w) :
      (hammingDist (encode u) (encode w) : ℝ) = blockLength m / 2 := by
    have hd : (2 : ℝ) * hammingDist (encode u) (encode w) = blockLength m := by
      unfold blockLength
      exact_mod_cast twice_codeword_distance huw
    linarith
  have hp := block_length_pos m
  constructor
  · intro w huw
    rw [hammingDist_self, Nat.cast_zero, zero_add, zero_add, half_distance w huw]
    constructor
    · linarith [mul_le_mul_of_nonneg_right hhalf hp.le]
    · have hbound : 1 / 2 ≤ 1 - θ := by linarith
      linarith [mul_le_mul_of_nonneg_left hbound hp.le]
  · rw [half_distance v huv]
    nlinarith [mul_pos hp hθ]

/-- An explicit length-two instance of the clean-codeword counterexample. -/
theorem equation_five_length_two :
    HasDecodingMargins (encode (0 : BinaryVector 1)) 0 (1 / 4) ∧
      (hammingDist (encode (0 : BinaryVector 1)) (encode (fun _ => 1)) : ℝ) <
        blockLength 1 * (1 / 2 + (1 / 4 : ℝ) / 2) := by
  apply equation_five_counterexample
  · intro h
    have he := congrFun h (0 : Fin 1)
    exact zero_ne_one he
  · norm_num
  · norm_num

end Qatlib.Papers.SimplexDec98.MainResults
