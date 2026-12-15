/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuadChar00.MainResults.Theorem3FiniteField
public import Qatlib.Papers.QuadChar00.MainResults.Lemma5FiniteField
public import Qatlib.Concepts.Search.Finding.WalkFind.UniformThree.HiddenSubgroupOracle
import Qatlib.Concepts.Algebraic.Arithmetic.FiniteFieldAlgo.GaussSums.TraceFourierEigenphase
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two-query finite-field quadratic character readout

Algorithm 3 of [VanDamHallgren2000] uses an extra dummy basis state. The zero-character
branch reveals the shift immediately. On the other branch, compute, phase and erase give
the signed amplitudes and retain the dummy amplitude. The dummy fills the zero frequency
after the known character correction, and the inverse trace Fourier transform returns the
shift up to the Gauss phase. The matrix is unitary by primitivity of the trace character.
This exact-transform model retains the distinction between the two measurement branches.

[Fixed source, p. 10](https://arxiv.org/pdf/quant-ph/0011067v2#page=10).
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped BigOperators
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.HspRecovery.CyclicRecovery
open Qatlib.Papers.QuadChar00.MainResults
open Qatlib.Concepts.FiniteFieldAlgo.GaussSums (fieldFourier field_fourier_unitary)

namespace Qatlib.Papers.QuadChar00.MainResults

/-- Nonzero and negative flags stored in two response bits. -/
abbrev CharacterAnswer := ZMod 2 × ZMod 2

/-- The dummy state represents a known character value of one. -/
def paddedCharacter {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (s : F) : Option F → ℤ
  | none => 1
  | some x => finiteFieldQuadChar F (x + s)

/-- The value oracle returns the nonzero and sign flags in mod-two response bits. -/
def characterFlags (c : ℤ) : CharacterAnswer :=
  (if c = 0 then 0 else 1, if c = -1 then 1 else 0)

section Query

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The first query starts in the uniform state over the field and its dummy. -/
def firstCharacterQuery (s : F) : QState (Option F × CharacterAnswer) :=
  Run (AddOracle (fun x => characterFlags (paddedCharacter s x))) [Step.query]
    (TensorState (Uniform (Option F)) (Ket 0))

/-- The event that the nonzero flag equals the specified bit. -/
def characterFlagEvent (b : ZMod 2) : Finset (Option F × CharacterAnswer) :=
  Finset.univ.filter (fun p => p.2.1 = b)

/-- Put the sign into phase and query again to clear the two response bits. -/
def eraseCharacterWord : Circuit (Option F × CharacterAnswer) :=
  [Step.gate (Matrix.diagonal fun p => if p.2.2 = 1 then -1 else 1), Step.query]

/-- The post-measurement branch after sign encoding and erasure, before rescaling its mass. -/
def signedCharacterBranch (s : F) : QState (Option F × CharacterAnswer) :=
  Run (AddOracle (fun x => characterFlags (paddedCharacter s x))) eraseCharacterWord
    (Collapse (firstCharacterQuery s) (characterFlagEvent 1))

/-- The padded values are exactly in the set of quadratic sign values. -/
private theorem padded_character_values (s : F) (x : Option F) :
    paddedCharacter s x = 0 ∨ paddedCharacter s x = 1 ∨ paddedCharacter s x = -1 := by
  cases x with
  | none => simp [paddedCharacter]
  | some x =>
    by_cases h : x + s = 0
    · simp [paddedCharacter, h, finiteFieldQuadChar]
    · exact Or.inr (quadraticChar_dichotomy h)

/-- Erasing the response produces the source's signed amplitudes with both response bits zero. -/
theorem signed_character_branch_apply (s : F) (x : Option F) (z : CharacterAnswer) :
    signedCharacterBranch s (x, z) = if z = 0 then
      (Real.sqrt (Fintype.card (Option F)) : ℂ)⁻¹ * (paddedCharacter s x : ℂ) else 0 := by
  let f := fun x : Option F => characterFlags (paddedCharacter s x)
  let v := f x
  have hcancel : ∀ z v : CharacterAnswer, z - v = v ↔ z = 0 := by decide
  have hclear : ∀ z v : CharacterAnswer, z - v - v = z := by decide
  unfold signedCharacterBranch eraseCharacterWord firstCharacterQuery
  simp only [run_gate, run_query, run_nil]
  simp only [applyGate_addOracle, applyGate_diagonal, collapse_apply]
  change (if (z - v).2 = 1 then -1 else 1) *
      (if (x, z - v) ∈ characterFlagEvent 1 then
        TensorState (Uniform (Option F)) (Ket 0) (x, z - v - v) else 0) = _
  rw [hclear z v]
  by_cases hz : z = 0
  · rw [(hcancel z v).mpr hz, hz]
    simp only [characterFlagEvent, Finset.mem_filter, Finset.mem_univ, true_and, TensorState,
      Ket, ↓reduceIte, mul_one, Uniform]
    change (if (characterFlags (paddedCharacter s x)).2 = 1 then -1 else 1) *
        (if (characterFlags (paddedCharacter s x)).1 = 1 then _ else 0) = _
    rcases padded_character_values s x with h | h | h <;> simp [characterFlags, h]
  · simp [TensorState, Ket, hz]

/-- The zero response flag occurs only at `-s` and directly yields that basis state. -/
theorem zero_character_branch_eq_ket (s : F) :
    Collapse (firstCharacterQuery s) (characterFlagEvent 0) =
      (Real.sqrt (Fintype.card (Option F)) : ℂ)⁻¹ •
        Ket ((some (-s), 0) : Option F × CharacterAnswer) := by
  funext p
  obtain ⟨x, z⟩ := p
  rw [collapse_apply]
  simp only [firstCharacterQuery, run_addOracle_zero_apply, characterFlagEvent,
    Finset.mem_filter, Finset.mem_univ, true_and, Uniform, Pi.smul_apply, smul_eq_mul]
  cases x with
  | none => by_cases hz : z = (1, 0) <;> simp [paddedCharacter, characterFlags, hz, Ket]
  | some x =>
    by_cases hx : x + s = 0
    · have hs : x = -s := eq_neg_of_add_eq_zero_left hx
      have hflag : characterFlags (paddedCharacter s (some x)) = 0 := by
        simp [paddedCharacter, finiteFieldQuadChar, hx, characterFlags]
      rw [hflag]
      by_cases hz : z = 0
      · subst z
        simp [hs, Ket]
      · simp [hz, hs, Ket]
    · have hs : x ≠ -s := fun h => hx (by simp [h])
      have hc : finiteFieldQuadChar F (x + s) ≠ 0 := fun h => hx (quadraticChar_eq_zero_iff.mp h)
      change (if z.1 = 0 then
        (if z = characterFlags (finiteFieldQuadChar F (x + s)) then _ else 0) else 0) = _
      by_cases hz : z = characterFlags (finiteFieldQuadChar F (x + s))
      · rw [hz]
        simp [characterFlags, hc, hs, Ket]
      · simp [hz, hs, Ket]

/-- The immediate branch has probability `1/(q+1)`. The other branch uses one additional
query and has the signed field amplitudes and the dummy amplitude restored on clean bits. -/
theorem shifted_character_query_readout (s : F) :
    QueryCount ([Step.query] : Circuit (Option F × CharacterAnswer)) = 1 ∧
    QueryCount ([Step.query] : Circuit (Option F × CharacterAnswer)) +
      QueryCount (eraseCharacterWord (F := F)) = 2 ∧
    MeasureProb (Collapse (firstCharacterQuery s) (characterFlagEvent 0)) Finset.univ =
      ((Fintype.card F : ℝ) + 1)⁻¹ ∧
    ∀ x, signedCharacterBranch s (x, 0) =
      (Real.sqrt (Fintype.card (Option F)) : ℂ)⁻¹ * (paddedCharacter s x : ℂ) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [zero_character_branch_eq_ket, measureProb_smul, measureProb_univ (normalized_ket _)]
    have hq : 0 ≤ (Fintype.card F : ℝ) + 1 := by positivity
    simp [norm_inv, inv_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Fintype.card_option, Real.sq_sqrt hq]
  · intro x
    simpa using signed_character_branch_apply s x 0

/-- The signed padded state with the conditional normalization from Algorithm 3. -/
def conditionalCharacterState (s : F) : QState (Option F) :=
  fun x => (Real.sqrt (Fintype.card F) : ℂ)⁻¹ * (paddedCharacter s x : ℂ)

/-- The sole zero of the padded character is the hidden negative shift. -/
private theorem padded_character_eq_zero (s : F) (x : Option F) :
    paddedCharacter s x = 0 ↔ x = some (-s) := by
  cases x with
  | none => simp [paddedCharacter]
  | some x =>
    simp only [paddedCharacter, finiteFieldQuadChar, quadraticChar_eq_zero_iff, Option.some.injEq]
    exact ⟨eq_neg_of_add_eq_zero_left, fun h => by simp [h]⟩

/-- The conditional state has exactly `q` unit-sign coefficients scaled by `1/√q`. -/
theorem normalized_conditional_character (s : F) : Normalized (conditionalCharacterState s) := by
  have hweight (x : Option F) : ‖conditionalCharacterState s x‖ ^ 2 =
      if x ≠ some (-s) then (Fintype.card F : ℝ)⁻¹ else 0 := by
    by_cases hx : x = some (-s)
    · have hz := (padded_character_eq_zero s x).mpr hx
      rw [conditionalCharacterState, hz]
      simp [hx]
    · have hn : paddedCharacter s x ≠ 0 := fun h => hx ((padded_character_eq_zero s x).mp h)
      have hs : ‖(paddedCharacter s x : ℂ)‖ = 1 := by
        rcases padded_character_values s x with h | h | h
        · exact (hn h).elim
        · simp [h]
        · simp [h]
      unfold conditionalCharacterState
      rw [norm_mul, hs, mul_one, norm_inv, inv_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
      simp [hx]
  unfold Normalized
  simp_rw [hweight]
  rw [← Finset.sum_filter]
  have hs : (Finset.univ.filter (fun x : Option F => x ≠ some (-s))) =
      Finset.univ.erase (some (-s)) := by
    ext x
    simp
  rw [hs, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_option, Nat.add_sub_cancel, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- The unnormalized branch is the conditional state scaled by the square root of its
selection probability. The erasure leaves the response at zero. -/
theorem character_branch_scale (s : F) (x : Option F) :
    signedCharacterBranch s (x, 0) =
      ((Real.sqrt (Fintype.card F) : ℂ) / (Real.sqrt (Fintype.card (Option F)) : ℂ)) *
        conditionalCharacterState s x := by
  have h : (Real.sqrt (Fintype.card F : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos (α := F)))).ne'
  rw [signed_character_branch_apply, ite_eq_left rfl, conditionalCharacterState]
  rw [div_eq_mul_inv, mul_comm (Real.sqrt (Fintype.card F) : ℂ), mul_assoc,
    ← mul_assoc (Real.sqrt (Fintype.card F) : ℂ), mul_inv_cancel₀ h, one_mul]

end Query

section Fourier

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

/-- The trace Fourier matrix entries in the sign convention of Algorithm 3. -/
def sourceTraceFourier : Matrix F F ℂ :=
  fun y x => (Real.sqrt (Fintype.card F) : ℂ)⁻¹ * traceAddChar p F (x * y)

/-- The normalized trace Fourier matrix is unitary on the whole field register. -/
theorem source_trace_fourier_unitary :
    sourceTraceFourier (F := F) p ∈ Matrix.unitaryGroup F ℂ := by
  have he : sourceTraceFourier (F := F) p = fieldFourier (traceAddChar p F) 1 := by
    ext y x
    simp [sourceTraceFourier, fieldFourier, div_eq_mul_inv, mul_comm]
  rw [he]
  exact field_fourier_unitary (traceAddChar_isPrimitive p F) one_ne_zero

/-- The unit phase of the Gauss sum in odd characteristic. -/
def characterGaussPhase : ℂ := finiteFieldGaussSum p F / (Real.sqrt (Fintype.card F) : ℂ)

/-- Perform the known character correction on nonzero frequencies and move the phased dummy
amplitude into frequency zero. -/
def fillZeroFrequency (s : F) : QState F :=
  fun y => if y = 0 then characterGaussPhase (F := F) p * conditionalCharacterState s none
    else (finiteFieldQuadChar F y : ℂ) *
      ApplyGate (sourceTraceFourier (F := F) p) (fun x => conditionalCharacterState s (some x)) y

/-- The corrected frequency vector is the Fourier column for `-s` multiplied by the common
Gauss phase. The dummy is essential for the equality at frequency zero. -/
theorem filled_character_frequency_eq_column (hp : p ≠ 2) (s : F) :
    fillZeroFrequency p s =
      characterGaussPhase (F := F) p • ApplyGate (sourceTraceFourier p) (Ket (-s)) := by
  funext y
  rw [Pi.smul_apply, smul_eq_mul, applyGate_eq_mulVec_ket]
  let r := (Real.sqrt (Fintype.card F) : ℂ)⁻¹
  by_cases hy : y = 0
  · subst y
    simp [fillZeroFrequency, sourceTraceFourier, conditionalCharacterState, paddedCharacter]
  · have hsum : ApplyGate (sourceTraceFourier (F := F) p)
        (fun x => conditionalCharacterState s (some x)) y =
        r * r * (∑ x : F, ((finiteFieldQuadChar F (x + s) : ℤ) : ℂ) *
          traceAddChar p F (x * y)) := by
      simp only [ApplyGate, Matrix.mulVec, dotProduct, sourceTraceFourier,
        conditionalCharacterState, paddedCharacter]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by dsimp [r]; ring
    have hsign : ((finiteFieldQuadChar F y : ℤ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast quadraticChar_sq_one hy
    unfold fillZeroFrequency
    rw [ite_eq_right hy, hsum, theorem3_traceFourier_amplitude p F hp s y]
    change (finiteFieldQuadChar F y : ℂ) *
        (r * r * (finiteFieldGaussSum p F * traceAddChar p F (-(s * y)) *
          (finiteFieldQuadChar F y : ℂ))) =
      (finiteFieldGaussSum p F * r) * (r * traceAddChar p F (-s * y))
    rw [neg_mul]
    calc
      _ = (finiteFieldQuadChar F y : ℂ)^2 *
          ((finiteFieldGaussSum p F * r) * (r * traceAddChar p F (-(s * y)))) := by ring
      _ = _ := by rw [hsign, one_mul]

/-- With the exact unitary trace Fourier transform, the nonzero branch returns `-s` with
unit Born probability. The observable shift is the additive inverse of the basis label. -/
theorem inverse_trace_readout_success (hp : p ≠ 2) (s : F) :
    BornProb (ApplyGate (sourceTraceFourier p)ᴴ (fillZeroFrequency p s)) (-s) = 1 := by
  have hunit : (sourceTraceFourier (F := F) p)ᴴ * sourceTraceFourier p = 1 := by
    exact Matrix.mem_unitaryGroup_iff'.mp (source_trace_fourier_unitary p)
  have hφ : ApplyGate (sourceTraceFourier p)ᴴ (fillZeroFrequency p s) =
      characterGaussPhase (F := F) p • Ket (-s) := by
    rw [filled_character_frequency_eq_column p hp]
    simp only [ApplyGate, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hunit, Matrix.one_mulVec]
  have : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  have hchar : ringChar F ≠ 2 := by rwa [ringChar.eq F p]
  have hnorm : ‖characterGaussPhase (F := F) p‖ = 1 := by
    rw [characterGaussPhase, norm_div, finiteFieldGaussSum_norm p F hchar,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), div_self]
    exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos (α := F)))).ne'
  rw [hφ]
  simp [BornProb, Pi.smul_apply, smul_eq_mul, Ket, hnorm]

/-- The two-branch exact algorithm uses at most two shifted-character queries. The first
branch directly identifies `-s`, and the other identifies `-s` by trace Fourier readout. -/
theorem exact_shifted_character_algorithm (hp : p ≠ 2) (s : F) :
    QueryCount ([Step.query] : Circuit (Option F × CharacterAnswer)) +
      QueryCount (eraseCharacterWord (F := F)) = 2 ∧
    Collapse (firstCharacterQuery s) (characterFlagEvent 0) =
      (Real.sqrt (Fintype.card (Option F)) : ℂ)⁻¹ • Ket ((some (-s), 0) : Option F × CharacterAnswer) ∧
    Normalized (conditionalCharacterState s) ∧
    (∀ x, signedCharacterBranch s (x, 0) =
      ((Real.sqrt (Fintype.card F) : ℂ) / (Real.sqrt (Fintype.card (Option F)) : ℂ)) *
        conditionalCharacterState s x) ∧
    BornProb (ApplyGate (sourceTraceFourier p)ᴴ (fillZeroFrequency p s)) (-s) = 1 := by
  exact ⟨rfl, zero_character_branch_eq_ket s, normalized_conditional_character s,
    character_branch_scale s, inverse_trace_readout_success p hp s⟩

end Fourier

end Qatlib.Papers.QuadChar00.MainResults
