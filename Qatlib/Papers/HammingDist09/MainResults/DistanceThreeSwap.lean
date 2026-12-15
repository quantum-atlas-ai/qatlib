/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HammingDist09.MainResults.Distance
public import Qatlib.Papers.HammingDist09.MainResults.PgmOptimal
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
import Qatlib.Foundations.Operator.Matrices.MatrixGeometry.State
import Qatlib.Papers.HammingDist09.MainResults.AlgorithmA
import Qatlib.Concepts.Circuit.Gates.GateVocabulary.GateVocab.CircuitRelabel

/-!
# Three- and five-bit learning with binary responses

[MeyerPommersheim2009], §6, proposes swapping the two response labels only at distance three
as another way to attain the three-bit success (4/5). This assignment has optimal
uniform-prior success (25/32). The maximizer is the minus response. The bound allows
every normalized response and every measurement on the data and response registers.

The Walsh basis gives the Gram spectrum of each binary distance rule. Positive diagonal
weights bound success uniformly, including singular query matrices. In the five-bit case
the optimum is 49/68 and the paper's swap at distances one and two attains it.
-/

@[expose] public section

set_option autoImplicit false

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder
open Qatlib.Foundations.PureStateMath (Normalized BornProb)
open Qatlib.Papers.HammingDist09.MainResults
open Qatlib.Papers.HammingDist09.MainResults.Distance (queryState queryState_gram queryState_gram_card)
open Qatlib.Papers.HammingDist09.MainResults.Measurement
  (outer rankOne rankOne_posSemidef rankOne_mul_self posSemidef_one_sub_rankOne
    measurementSuccess_eq_sum_dot rankOne_isometry_mulVec trace_mul_re_nonneg mul_rankOne_trace
    rankOne_isHermitian rankOne_mulVec_apply dot_mulVec_eq_sum)

namespace Qatlib.Papers.HammingDist09.MainResults

/-- The response vector after a conditional swap, indexed by the Boolean answer of the
distance test. -/
def swapResponse (ψ : Fin 2 → ℂ) (y : ZMod 2) : Fin 2 → ℂ :=
  if y = 0 then ψ else ![ψ 1, ψ 0]

/-- Source query states for a swap only at distance three, with the query labels complemented
so that the swap occurs exactly at the singleton query matching the hidden label. -/
noncomputable def distanceThreeQueryMatrix (ψ : Fin 2 → ℂ) : Matrix (Fin 16) (Fin 8) ℂ :=
  Matrix.of fun j a =>
    queryState (fun (a x : Fin 8) => if x = a then (1 : ZMod 2) else 0)
      (swapResponse ψ) (Real.sqrt (1 / 8 : ℝ) : ℂ) a (finProdFinEquiv.symm j)

private theorem dist_three_iff_compl (a x : Word 3) :
    Qatlib.Papers.HammingDist09.MainResults.dist a x = 3 ↔ x = compl a := by
  constructor
  · intro h
    by_contra hne
    have hpos := dist_pos_of_ne (Ne.symm hne)
    have hadd := dist_compl_add a x
    omega
  · rintro rfl
    exact dist_compl_self a

/-- In any numbering of the three-bit words, the complemented data-row labels implement
the original oracle's swap exactly when Hamming distance is three. -/
theorem distanceThreeQueryMatrix_source (ψ : Fin 2 → ℂ) (e : Fin 8 ≃ Word 3)
    (x a : Fin 8) (b : Fin 2) :
    distanceThreeQueryMatrix ψ (finProdFinEquiv (x, b)) a =
      (Real.sqrt (1 / 8 : ℝ) : ℂ) *
        swapResponse ψ (if Qatlib.Papers.HammingDist09.MainResults.dist
          (e a) (compl (e x)) = 3 then 1 else 0) b := by
  have hiff : Qatlib.Papers.HammingDist09.MainResults.dist (e a) (compl (e x)) = 3 ↔ x = a := by
    rw [dist_three_iff_compl]
    constructor
    · intro h
      have hh := congrArg (Qatlib.Papers.HammingDist09.MainResults.compl (n := 3)) h
      exact e.injective (by simpa only [compl_compl] using hh)
    · rintro rfl
      rfl
  simp [distanceThreeQueryMatrix, queryState, hiff]

private theorem flat_amplitude_square :
    star (Real.sqrt (1 / 8 : ℝ) : ℂ) * (Real.sqrt (1 / 8 : ℝ) : ℂ) = 1 / 8 := by
  rw [show star (Real.sqrt (1 / 8 : ℝ) : ℂ) = (Real.sqrt (1 / 8 : ℝ) : ℂ) by simp,
    ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  norm_num

private theorem response_norm_parts (ψ : Fin 2 → ℂ) (hψ : Normalized ψ) :
    Complex.normSq (ψ 0) + Complex.normSq (ψ 1) = 1 := by
  simpa [Normalized, BornProb, Fin.sum_univ_two, Complex.sq_norm] using hψ

private theorem swapResponse_norm (ψ : Fin 2 → ℂ) (hψ : Normalized ψ) (y : ZMod 2) :
    star (swapResponse ψ y) ⬝ᵥ swapResponse ψ y = 1 := by
  have hparts := response_norm_parts ψ hψ
  have h :
      star (ψ 0) * ψ 0 + star (ψ 1) * ψ 1 = 1 := by
    simp only [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_add, hparts]
    norm_num
  rcases zmod2_eq_zero_or_one y with rfl | rfl
  · simpa [swapResponse, dotProduct, Fin.sum_univ_two] using h
  · simpa [swapResponse, dotProduct, Fin.sum_univ_two, add_comm] using h

private theorem swapResponse_cross (ψ : Fin 2 → ℂ) (hψ : Normalized ψ)
    (y z : ZMod 2) (h : y ≠ z) :
    star (swapResponse ψ y) ⬝ᵥ swapResponse ψ z =
      ((1 - Complex.normSq (ψ 0 - ψ 1) : ℝ) : ℂ) := by
  have hparts := response_norm_parts ψ hψ
  have hcross :
      star (ψ 0) * ψ 1 + star (ψ 1) * ψ 0 =
        ((1 - Complex.normSq (ψ 0 - ψ 1) : ℝ) : ℂ) := by
    rw [Complex.normSq_sub, hparts, sub_sub_cancel]
    have hh := Complex.add_conj (ψ 0 * star (ψ 1))
    simpa [Complex.star_def, map_mul, mul_comm, add_comm] using hh
  rcases zmod2_eq_zero_or_one y with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one z with rfl | rfl
  · exact (h rfl).elim
  · simpa [swapResponse, dotProduct, Fin.sum_univ_two] using hcross
  · simpa [swapResponse, dotProduct, Fin.sum_univ_two, add_comm] using hcross
  · exact (h rfl).elim

private theorem singleton_swaps_hammingDist (a b : Fin 8) :
    hammingDist (fun (c x : Fin 8) => if x = c then (1 : ZMod 2) else 0) a b =
      if a = b then 0 else 2 := by
  unfold hammingDist
  by_cases hab : a = b
  · subst b
    simp
  · have hset : Finset.univ.filter
        (fun x : Fin 8 => (if x = a then (1 : ZMod 2) else 0) ≠ if x = b then 1 else 0) =
        {a, b} := by
      ext x
      by_cases ha : x = a <;> by_cases hb : x = b <;> simp_all
    rw [hset]
    simp [hab]

private theorem distanceThree_gram_entry (ψ : Fin 2 → ℂ) (hψ : Normalized ψ)
    (a b : Fin 8) :
    ((distanceThreeQueryMatrix ψ)ᴴ * distanceThreeQueryMatrix ψ) a b =
      if a = b then 1 else ((1 - Complex.normSq (ψ 0 - ψ 1) / 4 : ℝ) : ℂ) := by
  let amplitude : ℂ := Real.sqrt (1 / 8 : ℝ)
  let f (a x : Fin 8) : ZMod 2 := if x = a then 1 else 0
  let state := queryState f (swapResponse ψ) amplitude
  have hlabel :
      ((distanceThreeQueryMatrix ψ)ᴴ * distanceThreeQueryMatrix ψ) a b =
        star (state a) ⬝ᵥ state b := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, distanceThreeQueryMatrix,
      Matrix.of_apply, dotProduct, Pi.star_apply]
    exact finProdFinEquiv.symm.sum_comp (fun j => star (state a j) * state b j)
  rw [hlabel]
  have hscale : star amplitude * amplitude = (Fintype.card (Fin 8) : ℂ)⁻¹ := by
    simpa [amplitude] using flat_amplitude_square
  rw [queryState_gram_card f (swapResponse ψ) amplitude hscale
    (1 - Complex.normSq (ψ 0 - ψ 1)) (swapResponse_norm ψ hψ) (swapResponse_cross ψ hψ)]
  change _ * (_ + (hammingDist f a b : ℂ) * _) = _
  rw [show hammingDist f a b = if a = b then 0 else 2 from singleton_swaps_hammingDist a b]
  split_ifs
  · norm_num
  · norm_num
    ring

private noncomputable def flatEight : Fin 8 → ℂ := fun _ => Real.sqrt (1 / 8 : ℝ)

private theorem flatEight_norm : star flatEight ⬝ᵥ flatEight = 1 := by
  simp only [dotProduct, Pi.star_apply, flatEight, flat_amplitude_square]
  norm_num

private noncomputable def uniformProjection : Matrix (Fin 8) (Fin 8) ℂ :=
  rankOne flatEight

private theorem uniformProjection_apply (a b : Fin 8) :
    uniformProjection a b = 1 / 8 := by
  simpa only [uniformProjection, rankOne, outer, flatEight, mul_comm] using flat_amplitude_square

private noncomputable def gramBlock (a b : ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  a • (1 - uniformProjection) + b • uniformProjection

private theorem gramBlock_mul (a b c d : ℂ) :
    gramBlock a b * gramBlock c d = gramBlock (a * c) (b * d) := by
  have hPP : uniformProjection * uniformProjection = uniformProjection :=
    rankOne_mul_self flatEight flatEight_norm
  have hQP : (1 - uniformProjection) * uniformProjection = 0 := by
    simp [Matrix.sub_mul, hPP]
  have hPQ : uniformProjection * (1 - uniformProjection) = 0 := by
    simp [Matrix.mul_sub, hPP]
  have hQQ : (1 - uniformProjection) * (1 - uniformProjection) = 1 - uniformProjection := by
    rw [Matrix.sub_mul, hPQ, Matrix.one_mul, sub_zero]
  simp only [gramBlock, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    hPP, hQP, hPQ, hQQ, smul_smul, smul_zero, add_zero, zero_add]
  rw [mul_comm c a, mul_comm d b]

private theorem gramBlock_diagonal (a b : ℂ) (i : Fin 8) :
    gramBlock a b i i = (7 * a + b) / 8 := by
  simp [gramBlock, uniformProjection_apply, smul_eq_mul]
  ring

private theorem gramBlock_posSemidef {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (gramBlock (a : ℂ) (b : ℂ)).PosSemidef := by
  exact ((posSemidef_one_sub_rankOne flatEight flatEight_norm).smul
    (RCLike.ofReal_nonneg.mpr ha)).add
    ((rankOne_posSemidef flatEight).smul (RCLike.ofReal_nonneg.mpr hb))

private theorem distanceThree_gram (ψ : Fin 2 → ℂ) (hψ : Normalized ψ)
    (g : ℝ) (hg : g = 1 - Complex.normSq (ψ 0 - ψ 1) / 4) :
    (distanceThreeQueryMatrix ψ)ᴴ * distanceThreeQueryMatrix ψ =
      gramBlock ((1 - g : ℝ) : ℂ) ((1 + 7 * g : ℝ) : ℂ) := by
  ext a b
  rw [distanceThree_gram_entry ψ hψ a b, ← hg]
  by_cases hab : a = b <;> simp [gramBlock, uniformProjection_apply, smul_eq_mul, hab] <;> ring

private noncomputable def constantGramScore (g : ℝ) : ℝ :=
  ((7 * Real.sqrt (1 - g) + Real.sqrt (1 + 7 * g)) / 8) ^ 2

private theorem constantGram_measurement_optimal {N : ℕ} (B : Matrix (Fin N) (Fin 8) ℂ)
    (g : ℝ) (hg0 : 0 ≤ g) (hg1 : g < 1)
    (hG : Bᴴ * B = gramBlock ((1 - g : ℝ) : ℂ) ((1 + 7 * g : ℝ) : ℂ)) :
    ∃ X : Fin 8 → Matrix (Fin N) (Fin N) ℂ, IsMeasurement X ∧
      measurementSuccess B X = constantGramScore g ∧
        ∀ Y, IsMeasurement Y → measurementSuccess B Y ≤ measurementSuccess B X := by
  let x := Real.sqrt (1 - g)
  let y := Real.sqrt (1 + 7 * g)
  let d := (7 * x + y) / 8
  let S := gramBlock (x : ℂ) (y : ℂ)
  let T := gramBlock ((x⁻¹ : ℝ) : ℂ) ((y⁻¹ : ℝ) : ℂ)
  have hx : 0 < x := Real.sqrt_pos.2 (by linarith)
  have hy : 0 < y := Real.sqrt_pos.2 (by linarith)
  have hd : 0 < d := by dsimp [d]; positivity
  have hxSq : (x : ℂ) * (x : ℂ) = ((1 - g : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← pow_two]
    exact congrArg Complex.ofReal (Real.sq_sqrt (by linarith : 0 ≤ 1 - g))
  have hySq : (y : ℂ) * (y : ℂ) = ((1 + 7 * g : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← pow_two]
    exact congrArg Complex.ofReal (Real.sq_sqrt (by linarith : 0 ≤ 1 + 7 * g))
  have hG' : S * S = Bᴴ * B := by
    dsimp only [S]
    rw [gramBlock_mul, hG, hxSq, hySq]
  have hST : S * T = 1 := by
    dsimp only [S, T]
    rw [gramBlock_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hx.ne', mul_inv_cancel₀ hy.ne']
    simp [gramBlock]
  have hTS : T * S = 1 := by
    dsimp only [S, T]
    rw [gramBlock_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hx.ne', inv_mul_cancel₀ hy.ne']
    simp [gramBlock]
  have hdiag (i : Fin 8) : S i i = (d : ℂ) := by
    simpa only [d, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat] using gramBlock_diagonal (x : ℂ) (y : ℂ) i
  have hscore : (1 / (8 : ℝ)) * ∑ i : Fin 8, ((S i i) ^ 2).re = constantGramScore g := by
    simp_rw [hdiag, ← Complex.ofReal_pow, Complex.ofReal_re]
    norm_num [constantGramScore, d, x, y]
    ring
  obtain ⟨X, hX, hsucc, hbound⟩ := squareRoot_measurement_optimal (by decide) B S T
    (gramBlock_posSemidef hx.le hy.le)
    (gramBlock_posSemidef (inv_nonneg.mpr hx.le) (inv_nonneg.mpr hy.le)).isHermitian
    hG' hST hTS d hd hdiag
  exact ⟨X, hX, hsucc.trans hscore, hbound⟩

private theorem constantGramScore_le {g : ℝ} (hl : 1 / 2 ≤ g) (hu : g < 1) :
    constantGramScore g ≤ 25 / 32 := by
  let s := Real.sqrt (1 / 2 : ℝ)
  let x := Real.sqrt (1 - g)
  let y := Real.sqrt (1 + 7 * g)
  have hs : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 < y := Real.sqrt_pos.2 (by linarith)
  have hsSq : s ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hxSq : x ^ 2 = 1 - g := Real.sq_sqrt (by linarith)
  have hySq : y ^ 2 = 1 + 7 * g := Real.sq_sqrt (by linarith)
  have hxs : x ≤ s := Real.sqrt_le_sqrt (by linarith)
  have hfactor : (y - 3 * s) * (y + 3 * s) = 7 * (s - x) * (s + x) := by
    nlinarith only [hsSq, hxSq, hySq]
  have hmul := mul_le_mul_of_nonneg_left (show s + x ≤ y + 3 * s by linarith)
    (show 0 ≤ 7 * (s - x) by linarith)
  rw [← hfactor] at hmul
  have hdiff := (mul_le_mul_iff_left₀ (show 0 < y + 3 * s by positivity)).mp hmul
  have hsum : (7 * x + y) / 8 ≤ 10 * s / 8 := by linarith
  change ((7 * x + y) / 8) ^ 2 ≤ _
  calc
    _ ≤ (10 * s / 8) ^ 2 := by gcongr
    _ = 25 / 32 := by nlinarith only [hsSq]

private theorem constantGramScore_half : constantGramScore (1 / 2) = 25 / 32 := by
  have hs : (Real.sqrt (1 / 2 : ℝ)) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hscale : Real.sqrt (1 + 7 * (1 / 2 : ℝ)) = 3 * Real.sqrt (1 / 2 : ℝ) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by norm_num)]
    nlinarith only [hs]
  unfold constantGramScore
  rw [hscale, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  nlinarith only [hs]

private theorem distanceThree_identical_success (ψ : Fin 2 → ℂ) (hψ : Normalized ψ)
    (hflat : ψ 0 = ψ 1) (X : Fin 8 → Matrix (Fin 16) (Fin 16) ℂ) (hX : IsMeasurement X) :
    measurementSuccess (distanceThreeQueryMatrix ψ) X = 1 / 8 := by
  let B := distanceThreeQueryMatrix ψ
  let v (p : Fin 16) := B p 0
  have hswap (y : ZMod 2) : swapResponse ψ y = ψ := by
    rcases zmod2_eq_zero_or_one y with rfl | rfl
    · simp [swapResponse]
    · funext b
      fin_cases b <;> simp [swapResponse, hflat]
  have hcol (i : Fin 8) : (fun p => distanceThreeQueryMatrix ψ p i) = v := by
    funext p
    simp [B, v, distanceThreeQueryMatrix, queryState, hswap]
  have hv : star v ⬝ᵥ v = 1 := by
    simpa [v, B, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct] using
      distanceThree_gram_entry ψ hψ 0 0
  rw [measurementSuccess_eq_sum_dot]
  simp_rw [hcol]
  rw [← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec, hX.2, Matrix.one_mulVec, hv]
  norm_num

private theorem response_diff_normSq_le_two (ψ : Fin 2 → ℂ) (hψ : Normalized ψ) :
    Complex.normSq (ψ 0 - ψ 1) ≤ 2 := by
  have h := response_norm_parts ψ hψ
  have hplus := Complex.normSq_nonneg (ψ 0 + ψ 1)
  rw [Complex.normSq_add] at hplus
  rw [Complex.normSq_sub]
  linarith

/-- With the uniform hidden prior, no response preparation or POVM for the original
distance-three-only swap can exceed success (25/32). -/
theorem distanceThree_measurement_bound (ψ : Fin 2 → ℂ) (hψ : Normalized ψ)
    (X : Fin 8 → Matrix (Fin 16) (Fin 16) ℂ) (hX : IsMeasurement X) :
    measurementSuccess (distanceThreeQueryMatrix ψ) X ≤ 25 / 32 := by
  let δ := Complex.normSq (ψ 0 - ψ 1)
  have hδ : 0 ≤ δ := Complex.normSq_nonneg _
  by_cases hz : δ = 0
  · have hflat : ψ 0 = ψ 1 :=
      sub_eq_zero.mp (Complex.normSq_eq_zero.mp hz)
    rw [distanceThree_identical_success ψ hψ hflat X hX]
    norm_num
  · let g : ℝ := 1 - δ / 4
    have hg₀ : 1 / 2 ≤ g := by
      have hh := response_diff_normSq_le_two ψ hψ
      change δ ≤ 2 at hh
      dsimp [g]
      linarith
    have hg₁ : g < 1 := by
      have hpos := lt_of_le_of_ne hδ (Ne.symm hz)
      dsimp [g]
      linarith
    obtain ⟨Y, _, hY, hbound⟩ := constantGram_measurement_optimal
      (distanceThreeQueryMatrix ψ) g (by linarith) hg₁ (distanceThree_gram ψ hψ g rfl)
    exact (hbound X hX).trans (hY.le.trans (constantGramScore_le hg₀ hg₁))

private noncomputable def minusResponse : Fin 2 → ℂ :=
  ![(Real.sqrt (1 / 2 : ℝ) : ℂ), -(Real.sqrt (1 / 2 : ℝ) : ℂ)]

private theorem minusResponse_normalized : Normalized minusResponse := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
  norm_num [Normalized, BornProb, Fin.sum_univ_two, minusResponse, Complex.sq_norm,
    Complex.normSq_apply, ← pow_two, hs]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem minusResponse_diff : Complex.normSq (minusResponse 0 - minusResponse 1) = 2 := by
  simp [minusResponse, Complex.normSq_apply]

/-- The minus response attains the uniform-prior success (25/32) for the source
distance-three-only swap, giving the optimum for that assignment. -/
theorem distanceThree_measurement_attains :
    ∃ (ψ : Fin 2 → ℂ) (X : Fin 8 → Matrix (Fin 16) (Fin 16) ℂ),
      Normalized ψ ∧ IsMeasurement X ∧
        measurementSuccess (distanceThreeQueryMatrix ψ) X = 25 / 32 := by
  have hG := distanceThree_gram minusResponse minusResponse_normalized (1 / 2)
    (by rw [minusResponse_diff]; norm_num)
  obtain ⟨X, hX, hsucc, _⟩ := constantGram_measurement_optimal
    (distanceThreeQueryMatrix minusResponse) (1 / 2) (by norm_num) (by norm_num) hG
  exact ⟨minusResponse, X, minusResponse_normalized, hX, hsucc.trans constantGramScore_half⟩

/-- The three binary digits of the computational basis label. -/
def cubeWord (a : Fin 8) : Word 3 := fun j => if a.val.testBit j.val then 1 else 0

/-- The eight computational basis labels enumerate the three-bit words. -/
theorem cubeWord_bijective : Function.Bijective cubeWord := by
  apply (Fintype.bijective_iff_injective_and_card cubeWord).2
  constructor
  · change ∀ a b : Fin 8, cubeWord a = cubeWord b → a = b
    decide
  · have h := natCard_word 3
    rw [Nat.card_eq_fintype_card] at h
    rw [h]
    decide

/-- The binary response mask marks the distances at which the response is swapped. -/
def binaryResponseMask (code : Fin 16) (d : Fin 4) : ZMod 2 :=
  if code.val.testBit d.val then 1 else 0

/-- The sixteen masks include every binary response rule. -/
theorem binaryResponseMask_surjective : Function.Surjective binaryResponseMask := by
  change ∀ rule : Fin 4 → ZMod 2, ∃ code : Fin 16, binaryResponseMask code = rule
  decide

/-- The source answer on two basis labels is the response bit for their Hamming distance. -/
def binaryQueryAnswer (code : Fin 16) (a x : Fin 8) : ZMod 2 :=
  binaryResponseMask code
    ⟨Qatlib.Papers.HammingDist09.MainResults.dist (cubeWord a) (cubeWord x),
      Nat.lt_succ_of_le (dist_le (cubeWord a) (cubeWord x))⟩

/-- The equal-superposition query matrix for a binary response rule and response vector. -/
noncomputable def threeBitBinaryQueryMatrix (code : Fin 16) (ψ : Fin 2 → ℂ) :
    Matrix (Fin 16) (Fin 8) ℂ :=
  Matrix.of fun j a => queryState (binaryQueryAnswer code) (swapResponse ψ)
    (Real.sqrt (1 / 8 : ℝ) : ℂ) a (finProdFinEquiv.symm j)

private def rawWalsh (a w : Fin 8) : ℤ :=
  (-1 : ℤ) ^ (dot (cubeWord a) (cubeWord w)).val

private def querySign (code : Fin 16) (x a : Fin 8) : ℤ :=
  if binaryQueryAnswer code a x = 0 then 1 else -1

private def walshMultiplier (code : Fin 16) (w : Fin 8) : ℤ :=
  ∑ x : Fin 8, querySign code x 0 * rawWalsh x w

private noncomputable def flatWalsh : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun x w => (Real.sqrt (1 / 8 : ℝ) : ℂ) * (rawWalsh x w : ℂ)

private noncomputable def signMatrix (code : Fin 16) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun x a => (querySign code x a : ℂ)

private theorem rawWalsh_sign (a w : Fin 8) :
    rawWalsh a w = 1 ∨ rawWalsh a w = -1 := by
  have h : ∀ a w : Fin 8, rawWalsh a w = 1 ∨ rawWalsh a w = -1 := by decide
  exact h a w

private theorem rawWalsh_gram (a w : Fin 8) :
    (∑ x : Fin 8, rawWalsh x a * rawWalsh x w) = if a = w then 8 else 0 := by
  have h : ∀ a w : Fin 8,
      (∑ x : Fin 8, rawWalsh x a * rawWalsh x w) = if a = w then 8 else 0 := by decide
  exact h a w

private theorem rawWalsh_diagonalizes (code : Fin 16) (x w : Fin 8) :
    (∑ a : Fin 8, querySign code x a * rawWalsh a w) =
      rawWalsh x w * walshMultiplier code w := by
  have h : ∀ code : Fin 16, ∀ x w : Fin 8,
      (∑ a : Fin 8, querySign code x a * rawWalsh a w) =
        rawWalsh x w * walshMultiplier code w := by decide
  exact h code x w

private theorem walshMultiplier_zero_mask (i : Fin 8) :
    walshMultiplier 0 i = if i = 0 then 8 else 0 := by
  have h : ∀ i : Fin 8, walshMultiplier 0 i = if i = 0 then 8 else 0 := by decide
  exact h i

private theorem flatWalsh_entry_norm (a w : Fin 8) :
    star (flatWalsh a w) * flatWalsh a w = 1 / 8 := by
  rcases rawWalsh_sign a w with h | h
  · simpa only [flatWalsh, Matrix.of_apply, h, Int.cast_one, mul_one] using flat_amplitude_square
  · simpa only [flatWalsh, Matrix.of_apply, h, Int.cast_neg, Int.cast_one, mul_neg, mul_one,
      star_neg, neg_mul, neg_neg] using flat_amplitude_square

private theorem flatWalsh_adjoint_mul : flatWalshᴴ * flatWalsh = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm (x : Fin 8) :
      flatWalshᴴ a x * flatWalsh x b =
        (1 / 8 : ℂ) * ((rawWalsh x a * rawWalsh x b : ℤ) : ℂ) := by
    simp only [flatWalsh, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul,
      star_intCast, Int.cast_mul]
    calc
      _ = (star (Real.sqrt (1 / 8 : ℝ) : ℂ) * (Real.sqrt (1 / 8 : ℝ) : ℂ)) *
          ((rawWalsh x a : ℂ) * (rawWalsh x b : ℂ)) := by ring
      _ = _ := by rw [flat_amplitude_square]
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← Int.cast_sum, rawWalsh_gram a b]
  split_ifs <;> norm_num

private theorem flatWalsh_mul_adjoint : flatWalsh * flatWalshᴴ = 1 :=
  mul_eq_one_comm.mp flatWalsh_adjoint_mul

private theorem signMatrix_mul_flatWalsh (code : Fin 16) :
    signMatrix code * flatWalsh =
      flatWalsh * Matrix.diagonal (fun w => (walshMultiplier code w : ℂ)) := by
  ext x w
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  change (∑ a : Fin 8, (querySign code x a : ℂ) *
    ((Real.sqrt (1 / 8 : ℝ) : ℂ) * (rawWalsh a w : ℂ))) =
      ((Real.sqrt (1 / 8 : ℝ) : ℂ) * (rawWalsh x w : ℂ)) * (walshMultiplier code w : ℂ)
  simp_rw [show ∀ a : Fin 8, (querySign code x a : ℂ) *
      ((Real.sqrt (1 / 8 : ℝ) : ℂ) * (rawWalsh a w : ℂ)) =
      (Real.sqrt (1 / 8 : ℝ) : ℂ) * ((querySign code x a * rawWalsh a w : ℤ) : ℂ) by
    intro a
    push_cast
    ring]
  rw [← Finset.mul_sum, ← Int.cast_sum, rawWalsh_diagonalizes code x w, Int.cast_mul]
  ring

private theorem signMatrix_zero_apply (x a : Fin 8) : signMatrix 0 x a = 1 := by
  change (querySign 0 x a : ℂ) = 1
  have h : ∀ x a : Fin 8, querySign 0 x a = 1 := by decide
  rw [h]
  norm_num

private theorem binary_query_gram (code : Fin 16) (ψ : Fin 2 → ℂ) (hψ : Normalized ψ)
    (t : ℝ) (ht : t = Complex.normSq (ψ 0 - ψ 1) / 2) :
    (threeBitBinaryQueryMatrix code ψ)ᴴ * threeBitBinaryQueryMatrix code ψ =
      ((1 - t : ℝ) : ℂ) • (signMatrix 0) +
        ((t / 8 : ℝ) : ℂ) • ((signMatrix code)ᴴ * signMatrix code) := by
  ext a b
  let amplitude : ℂ := Real.sqrt (1 / 8 : ℝ)
  let state := queryState (binaryQueryAnswer code) (swapResponse ψ) amplitude
  have hlabel :
      ((threeBitBinaryQueryMatrix code ψ)ᴴ * threeBitBinaryQueryMatrix code ψ) a b =
        star (state a) ⬝ᵥ state b := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, threeBitBinaryQueryMatrix,
      Matrix.of_apply, dotProduct, Pi.star_apply]
    exact finProdFinEquiv.symm.sum_comp (fun j => star (state a j) * state b j)
  have hscale : star amplitude * amplitude = (Fintype.card (Fin 8) : ℂ)⁻¹ := by
    simpa [amplitude] using flat_amplitude_square
  rw [hlabel, queryState_gram _ _ _ hscale]
  have hcoeff (x : Fin 8) :
      star (swapResponse ψ (binaryQueryAnswer code a x)) ⬝ᵥ
          swapResponse ψ (binaryQueryAnswer code b x) =
        ((1 - t : ℝ) : ℂ) +
          (t : ℂ) * ((querySign code x a * querySign code x b : ℤ) : ℂ) := by
    rcases zmod2_eq_zero_or_one (binaryQueryAnswer code a x) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (binaryQueryAnswer code b x) with hb | hb
    · simp [querySign, ha, hb, swapResponse_norm ψ hψ]
    · have h01 : (0 : ZMod 2) ≠ 1 := by decide
      simp [querySign, ha, hb, swapResponse_cross ψ hψ _ _ h01, ht]
      ring
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp [querySign, ha, hb, swapResponse_cross ψ hψ _ _ h10, ht]
      ring
    · simp [querySign, ha, hb, swapResponse_norm ψ hψ]
  simp_rw [hcoeff]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [signMatrix_zero_apply, mul_one]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, signMatrix, Matrix.of_apply, star_intCast,
    Int.cast_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  push_cast
  ring

private noncomputable def binaryGramEigenvalue (code : Fin 16) (t : ℝ) (i : Fin 8) : ℝ :=
  (if i = 0 then 8 * (1 - t) else 0) + t * (walshMultiplier code i : ℝ) ^ 2 / 8

private theorem binary_query_walsh_gram (code : Fin 16) (ψ : Fin 2 → ℂ) (hψ : Normalized ψ)
    (t : ℝ) (ht : t = Complex.normSq (ψ 0 - ψ 1) / 2) :
    (threeBitBinaryQueryMatrix code ψ * flatWalsh)ᴴ *
        (threeBitBinaryQueryMatrix code ψ * flatWalsh) =
      Matrix.diagonal (fun i => (binaryGramEigenvalue code t i : ℂ)) := by
  let B := threeBitBinaryQueryMatrix code ψ
  have hdiag (p : Fin 16) :
      flatWalshᴴ * signMatrix p * flatWalsh =
        Matrix.diagonal (fun w => (walshMultiplier p w : ℂ)) := by
    rw [Matrix.mul_assoc, signMatrix_mul_flatWalsh, ← Matrix.mul_assoc,
      flatWalsh_adjoint_mul, Matrix.one_mul]
  have hsq :
      flatWalshᴴ * ((signMatrix code)ᴴ * signMatrix code) * flatWalsh =
        Matrix.diagonal (fun w => (walshMultiplier code w : ℂ) ^ 2) := by
    calc
      _ = (signMatrix code * flatWalsh)ᴴ * (signMatrix code * flatWalsh) := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by
        rw [signMatrix_mul_flatWalsh, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
        have hstar : star (fun i : Fin 8 => (walshMultiplier code i : ℂ)) =
            fun i => (walshMultiplier code i : ℂ) := by
          funext i
          simp
        rw [hstar]
        calc
          _ = (Matrix.diagonal (fun i => (walshMultiplier code i : ℂ))) *
              (flatWalshᴴ * flatWalsh) * (Matrix.diagonal (fun i => (walshMultiplier code i : ℂ))) := by
            simp only [Matrix.mul_assoc]
          _ = _ := by
            rw [flatWalsh_adjoint_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            simp only [pow_two]
  change (B * flatWalsh)ᴴ * (B * flatWalsh) = _
  calc
    _ = flatWalshᴴ * (Bᴴ * B) * flatWalsh := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = ((1 - t : ℝ) : ℂ) • (flatWalshᴴ * signMatrix 0 * flatWalsh) +
        ((t / 8 : ℝ) : ℂ) • (flatWalshᴴ * ((signMatrix code)ᴴ * signMatrix code) * flatWalsh) := by
      rw [show Bᴴ * B = _ from binary_query_gram code ψ hψ t ht]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = _ := by
      rw [hdiag 0, hsq, ← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.diagonal_add]
      congr 1
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [walshMultiplier_zero_mask]
      by_cases hi : i = 0 <;> simp [binaryGramEigenvalue, hi] <;> ring

private theorem sqrtCast_star_mul {r : ℝ} (hr : 0 ≤ r) :
    star (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by
  rw [show star (Real.sqrt r : ℂ) = (Real.sqrt r : ℂ) by simp, ← Complex.ofReal_mul,
    ← pow_two, Real.sq_sqrt hr]

private theorem scaled_identity_sub_rankOne {n : ℕ} (c : Fin n → ℂ) {d : ℝ} (hd : 0 < d)
    (hc : star c ⬝ᵥ c = (d : ℂ)) :
    (((d : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) - rankOne c).PosSemidef := by
  let q : ℂ := Real.sqrt d
  have hq : q ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hd).ne'
  have hqstar : star q = q := by simp [q]
  have hqmul : q * q = (d : ℂ) := by
    have h : star q * q = (d : ℂ) := sqrtCast_star_mul hd.le
    rwa [hqstar] at h
  let u (i : Fin n) := c i / q
  have hu : star u ⬝ᵥ u = 1 := by
    rw [dotProduct]
    have hs (i : Fin n) : star (u i) * u i = (star (c i) * c i) / (q * q) := by
      simp only [u, star_div₀, hqstar]
      field_simp
    simp_rw [Pi.star_apply, hs]
    rw [← Finset.sum_div]
    change (star c ⬝ᵥ c) / (q * q) = 1
    rw [hc, hqmul]
    exact div_self (Complex.ofReal_ne_zero.mpr hd.ne')
  have hmat :
      (d : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) - rankOne u) =
        (d : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - rankOne c := by
    rw [smul_sub]
    congr 1
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, rankOne, outer, u, star_div₀, hqstar]
    rw [← hqmul]
    field_simp
  rw [← hmat]
  exact (posSemidef_one_sub_rankOne u hu).smul (RCLike.ofReal_nonneg.mpr hd.le)

private theorem paper_effect_posSemidef {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : IsPSD A) : A.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  obtain ⟨hh, hq⟩ := hA
  refine ⟨hh, fun v => ?_⟩
  have hc : star (star v ⬝ᵥ (A *ᵥ v)) = star v ⬝ᵥ (A *ᵥ v) := by
    rw [← mul_rankOne_trace, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      (rankOne_isHermitian v).eq, hh, Matrix.trace_mul_comm]
  have him := Complex.conj_eq_iff_im.mp hc
  have hre := hq v
  rw [← dot_mulVec_eq_sum] at hre
  exact RCLike.le_iff_re_im.mpr ⟨by simpa using hre, by simpa using him.symm⟩

/-- Positive diagonal weights in a flat unitary basis give a dual bound for the measurement. -/
private theorem measurement_bound_of_flat_weights {N M : ℕ}
    (W : Matrix (Fin M) (Fin M) ℂ) (hW : W * Wᴴ = 1) (hM : 0 < M)
    (hWflat : ∀ a i, star (W a i) * W a i = 1 / (M : ℂ))
    (B : Matrix (Fin N) (Fin M) ℂ) (eigenvalue weight : Fin M → ℝ)
    (hweight : ∀ i, 0 < weight i)
    (hG : (B * W)ᴴ * (B * W) =
      Matrix.diagonal (fun i => (eigenvalue i : ℂ)))
    (X : Fin M → Matrix (Fin N) (Fin N) ℂ) (hX : IsMeasurement X) :
    measurementSuccess B X ≤ ((∑ i, weight i) / (M : ℝ) ^ 2) * (∑ i, eigenvalue i / weight i) := by
  have : NeZero M := ⟨hM.ne'⟩
  let root (i : Fin M) := Real.sqrt (weight i)
  let D := Matrix.diagonal (fun i => (root i : ℂ))
  let Dinv := Matrix.diagonal (fun i : Fin M => (((root i)⁻¹ : ℝ) : ℂ))
  let L := (B * W) * Dinv
  let V := D * Wᴴ
  let d := (∑ i, weight i) / (M : ℝ)
  have hd : 0 < d := by
    dsimp [d]
    exact div_pos (Finset.sum_pos (fun i _ => hweight i) Finset.univ_nonempty) (Nat.cast_pos.mpr hM)
  have hroot (i : Fin M) : 0 < root i := Real.sqrt_pos.2 (hweight i)
  have hrootSq (i : Fin M) : root i ^ 2 = weight i := Real.sq_sqrt (hweight i).le
  have hDD : Dinv * D = 1 := by
    dsimp only [Dinv, D]
    rw [Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hroot i).ne', Complex.ofReal_one]
  have hLV : L * V = B := by
    calc
      _ = (B * W) * (Dinv * D) * Wᴴ := by
        simp only [L, V, Matrix.mul_assoc]
      _ = _ := by
        rw [hDD, Matrix.mul_one, Matrix.mul_assoc, hW, Matrix.mul_one]
  let c (a : Fin M) (i : Fin M) := V i a
  have hcol (a : Fin M) : L *ᵥ c a = fun j => B j a := by
    funext j
    exact congrArg (fun (M : Matrix (Fin N) (Fin M) ℂ) => M j a) hLV
  have hci (a i : Fin M) : c a i = (root i : ℂ) * star (W a i) := by
    simp [c, V, D, Matrix.diagonal_mul, Matrix.conjTranspose_apply]
  have hcnorm (a : Fin M) : star (c a) ⬝ᵥ c a = (d : ℂ) := by
    simp only [dotProduct, Pi.star_apply, hci]
    have hterm (i : Fin M) :
        star ((root i : ℂ) * star (W a i)) *
          ((root i : ℂ) * star (W a i)) = ((weight i / (M : ℝ) : ℝ) : ℂ) := by
      calc
        _ = (star (root i : ℂ) * (root i : ℂ)) *
            (star (W a i) * W a i) := by
          simp only [star_mul, star_star]
          ring
        _ = _ := by
          rw [sqrtCast_star_mul (hweight i).le, hWflat a i]
          push_cast
          ring
    simp_rw [hterm]
    rw [← Complex.ofReal_sum, ← Finset.sum_div]
  have hDinv : Dinvᴴ = Dinv := by
    simp [Dinv, Matrix.diagonal_conjTranspose]
  have hLL : Lᴴ * L = Matrix.diagonal (fun i => ((eigenvalue i / weight i : ℝ) : ℂ)) := by
    calc
      _ = Dinv * ((B * W)ᴴ * (B * W)) * Dinv := by
        simp only [L, Matrix.conjTranspose_mul, hDinv, Matrix.mul_assoc]
      _ = _ := by
        rw [hG]
        dsimp only [Dinv]
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1
        funext i
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj]
        rw [← hrootSq i]
        field_simp [(hroot i).ne']
  have hdominance (a : Fin M) :
      (((d : ℂ) • (L * Lᴴ)) - rankOne (fun j => B j a)).PosSemidef := by
    have h := (scaled_identity_sub_rankOne (c a) hd (hcnorm a)).mul_mul_conjTranspose_same L
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      ← rankOne_isometry_mulVec, hcol] at h
    exact h
  let dual := (d : ℂ) • (L * Lᴴ)
  have hineq (a : Fin M) :
      (star (fun j => B j a) ⬝ᵥ (X a *ᵥ (fun j => B j a))).re ≤ (X a * dual).trace.re := by
    have h := trace_mul_re_nonneg (paper_effect_posSemidef (hX.1 a)) (hdominance a)
    rw [Matrix.mul_sub, Matrix.trace_sub, mul_rankOne_trace, Complex.sub_re] at h
    exact sub_nonneg.mp h
  have htrace : (∑ a : Fin M, (X a * dual).trace.re) =
      d * (∑ i : Fin M, eigenvalue i / weight i) := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hX.2, Matrix.one_mul]
    dsimp only [dual]
    rw [Matrix.trace_smul, Matrix.trace_mul_comm, hLL]
    simp [Matrix.trace]
  rw [measurementSuccess_eq_sum_dot]
  calc
    _ ≤ (1 / (M : ℝ)) * ∑ a : Fin M, (X a * dual).trace.re :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hineq a) (by positivity)
    _ = _ := by
      rw [htrace]
      dsimp [d]
      field_simp [show (M : ℝ) ≠ 0 from (Nat.cast_pos.mpr hM).ne']

private theorem measurement_bound_of_walsh_weights {N : ℕ}
    (B : Matrix (Fin N) (Fin 8) ℂ) (eigenvalue weight : Fin 8 → ℝ)
    (hweight : ∀ i, 0 < weight i)
    (hG : (B * flatWalsh)ᴴ * (B * flatWalsh) =
      Matrix.diagonal (fun i => (eigenvalue i : ℂ)))
    (X : Fin 8 → Matrix (Fin N) (Fin N) ℂ) (hX : IsMeasurement X) :
    measurementSuccess B X ≤ ((∑ i, weight i) / 64) * (∑ i, eigenvalue i / weight i) := by
  have hh := measurement_bound_of_flat_weights flatWalsh flatWalsh_mul_adjoint (by decide)
    flatWalsh_entry_norm B eigenvalue weight hweight hG X hX
  norm_num at hh
  exact hh

private def certificateWeight (code : Fin 16) (i : Fin 8) : ℕ :=
  if (walshMultiplier code 0).natAbs = 2 then
    if i = 0 then 20 else if i = 7 then 36 else 12
  else if (walshMultiplier code 0).natAbs = 6 then
    if i = 0 then 12 else 4
  else if i = 0 ∨ walshMultiplier code i ≠ 0 then 4 else 1

private def certificateReciprocalNumerator (code : Fin 16) (i : Fin 8) : ℕ :=
  180 / certificateWeight code i

private theorem certificateWeight_clears_denominator (code : Fin 16) (i : Fin 8) :
    certificateWeight code i * certificateReciprocalNumerator code i = 180 := by
  have h : ∀ code : Fin 16, ∀ i : Fin 8,
      certificateWeight code i * certificateReciprocalNumerator code i = 180 := by decide
  exact h code i

private theorem certificateWeight_pos (code : Fin 16) (i : Fin 8) :
    0 < certificateWeight code i := by
  have h : ∀ code : Fin 16, ∀ i : Fin 8, 0 < certificateWeight code i := by decide
  exact h code i

private theorem integer_certificate_zero (code : Fin 16) :
    5 * (∑ i : Fin 8, certificateWeight code i) ≤ 32 * certificateWeight code 0 := by
  have h : ∀ code : Fin 16,
      5 * (∑ i : Fin 8, certificateWeight code i) ≤ 32 * certificateWeight code 0 := by decide
  exact h code

private theorem integer_certificate_one (code : Fin 16) :
    5 * (∑ i : Fin 8, certificateWeight code i : ℤ) *
      (∑ i : Fin 8, (walshMultiplier code i) ^ 2 * (certificateReciprocalNumerator code i : ℤ)) ≤
      2048 * 180 := by
  have h : ∀ code : Fin 16, 5 * (∑ i : Fin 8, certificateWeight code i : ℤ) *
      (∑ i : Fin 8, (walshMultiplier code i) ^ 2 * (certificateReciprocalNumerator code i : ℤ)) ≤
      2048 * 180 := by decide
  exact h code

/-- For all sixteen binary distance response rules, every normalized response and every
POVM have uniform-prior three-bit success at most (4/5). -/
theorem threeBitBinary_measurement_bound (code : Fin 16) (ψ : Fin 2 → ℂ) (hψ : Normalized ψ)
    (X : Fin 8 → Matrix (Fin 16) (Fin 16) ℂ) (hX : IsMeasurement X) :
    measurementSuccess (threeBitBinaryQueryMatrix code ψ) X ≤ 4 / 5 := by
  let t := Complex.normSq (ψ 0 - ψ 1) / 2
  let w (i : Fin 8) : ℝ := certificateWeight code i
  have ht₀ : 0 ≤ t := div_nonneg (Complex.normSq_nonneg _) (by norm_num)
  have ht₁ : t ≤ 1 := by
    have h := response_diff_normSq_le_two ψ hψ
    dsimp [t]
    linarith
  have hweight (i : Fin 8) : 0 < w i := Nat.cast_pos.mpr (certificateWeight_pos code i)
  have hbound := measurement_bound_of_walsh_weights (threeBitBinaryQueryMatrix code ψ)
    (binaryGramEigenvalue code t) w hweight (binary_query_walsh_gram code ψ hψ t rfl) X hX
  let A := (∑ i : Fin 8, w i) / 64
  let E₀ := 8 / w 0
  let E₁ := ∑ i : Fin 8, (((walshMultiplier code i : ℝ) ^ 2 / 8) / w i)
  have hE₀ : A * E₀ ≤ 4 / 5 := by
    have h : (5 : ℝ) * (∑ i : Fin 8, w i) ≤ 32 * w 0 := by
      have hNat := (Nat.cast_le (α := ℝ)).mpr (integer_certificate_zero code)
      simpa [w] using hNat
    have hpos := hweight 0
    dsimp only [A, E₀]
    rw [show (∑ i : Fin 8, w i) / 64 * (8 / w 0) = (∑ i : Fin 8, w i) / (8 * w 0) by
      field_simp [hpos.ne']
      ring]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hE₁ : A * E₁ ≤ 4 / 5 := by
    let C := ∑ i : Fin 8, (walshMultiplier code i : ℝ) ^ 2 * (certificateReciprocalNumerator code i : ℝ)
    have h : (5 : ℝ) * (∑ i : Fin 8, w i) * C ≤ 2048 * 180 := by
      have hInt := (Int.cast_le (R := ℝ)).mpr (integer_certificate_one code)
      simpa [w, C, show (2048 : ℝ) * 180 = 368640 by norm_num] using hInt
    have hinv (i : Fin 8) : (w i)⁻¹ = (certificateReciprocalNumerator code i : ℝ) / 180 := by
      have hi : w i * (certificateReciprocalNumerator code i : ℝ) = 180 := by
        have hiNat := congrArg (fun n : ℕ => (n : ℝ)) (certificateWeight_clears_denominator code i)
        simpa [w] using hiNat
      apply (eq_div_iff (by norm_num : (180 : ℝ) ≠ 0)).2
      rw [← hi, ← mul_assoc, inv_mul_cancel₀ (hweight i).ne', one_mul]
    have he : E₁ = C / 1440 := by
      dsimp only [E₁, C]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [div_eq_mul_inv, div_eq_mul_inv]
      rw [hinv i]
      ring
    rw [he]
    dsimp [A]
    nlinarith only [h]
  have hterm (i : Fin 8) : binaryGramEigenvalue code t i / w i =
      (1 - t) * (if i = 0 then 8 / w i else 0) +
        t * (((walshMultiplier code i : ℝ) ^ 2 / 8) / w i) := by
    by_cases hi : i = 0 <;> simp [binaryGramEigenvalue, hi, add_div] <;> ring
  have hsum : (∑ i : Fin 8, binaryGramEigenvalue code t i / w i) = (1 - t) * E₀ + t * E₁ := by
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [E₀, E₁]
  calc
    _ ≤ A * (∑ i : Fin 8, binaryGramEigenvalue code t i / w i) := hbound
    _ = (1 - t) * (A * E₀) + t * (A * E₁) := by rw [hsum]; ring
    _ ≤ (1 - t) * (4 / 5) + t * (4 / 5) :=
      add_le_add (mul_le_mul_of_nonneg_left hE₀ (sub_nonneg.mpr ht₁))
        (mul_le_mul_of_nonneg_left hE₁ ht₀)
    _ = _ := by ring

/-- The mask of value two swaps at distance one and leaves other distances unchanged. -/
theorem distanceOne_mask (d : Fin 4) :
    binaryResponseMask 2 d = if d = 1 then 1 else 0 := by
  have h : ∀ d : Fin 4, binaryResponseMask 2 d = if d = 1 then 1 else 0 := by decide
  exact h d

private def distanceOneWeight (i : Fin 8) : ℕ :=
  if i = 0 then 5 else if i = 7 then 9 else 3

private theorem distanceOne_eigenvalues (i : Fin 8) :
    ((if i = 0 then 64 else 0) + 9 * walshMultiplier 2 i ^ 2 : ℤ) =
      4 * (distanceOneWeight i : ℤ) ^ 2 := by
  have h : ∀ i : Fin 8,
      ((if i = 0 then 64 else 0) + 9 * walshMultiplier 2 i ^ 2 : ℤ) =
        4 * (distanceOneWeight i : ℤ) ^ 2 := by decide
  exact h i

private noncomputable def distanceOneResponse : Fin 2 → ℂ :=
  ![((2 * Real.sqrt (1 / 5 : ℝ) : ℝ) : ℂ), ((-Real.sqrt (1 / 5 : ℝ) : ℝ) : ℂ)]

private theorem fifth_sqrt_sq : Real.sqrt (1 / 5 : ℝ) ^ 2 = 1 / 5 :=
  Real.sq_sqrt (by norm_num)

private theorem distanceOneResponse_normalized : Normalized distanceOneResponse := by
  simp [Normalized, distanceOneResponse, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_ofReal]
  norm_num

private theorem distanceOneResponse_parameter :
    (9 / 10 : ℝ) = Complex.normSq (distanceOneResponse 0 - distanceOneResponse 1) / 2 := by
  let s := Real.sqrt (1 / 5 : ℝ)
  change (9 / 10 : ℝ) = Complex.normSq (((2 * s : ℝ) : ℂ) - ((-s : ℝ) : ℂ)) / 2
  rw [← Complex.ofReal_sub, Complex.normSq_ofReal]
  dsimp [s]
  nlinarith [fifth_sqrt_sq]

/-- Conjugates a real diagonal matrix by the chosen flat basis. -/
private noncomputable def diagonalInFlatBasis {M : ℕ} (W : Matrix (Fin M) (Fin M) ℂ)
    (f : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  W * Matrix.diagonal (fun i => (f i : ℂ)) * Wᴴ

/-- Conjugation by a unitary basis preserves pointwise multiplication of the diagonal. -/
private theorem diagonalInFlatBasis_mul {M : ℕ} {W : Matrix (Fin M) (Fin M) ℂ}
    (hW : Wᴴ * W = 1) (f g : Fin M → ℝ) :
    diagonalInFlatBasis W f * diagonalInFlatBasis W g =
      diagonalInFlatBasis W (fun i => f i * g i) := by
  unfold diagonalInFlatBasis
  calc
    _ = W * (Matrix.diagonal (fun i => (f i : ℂ)) * (Wᴴ * W) *
        Matrix.diagonal (fun i => (g i : ℂ))) * Wᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hW, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      simp only [Complex.ofReal_mul]

/-- The constant diagonal one gives the identity in a unitary basis. -/
private theorem diagonalInFlatBasis_one {M : ℕ} {W : Matrix (Fin M) (Fin M) ℂ}
    (hW : W * Wᴴ = 1) : diagonalInFlatBasis W (fun _ => 1) = 1 := by
  simp [diagonalInFlatBasis, Matrix.diagonal_one, hW]

/-- A nonnegative diagonal gives a positive semidefinite matrix after conjugation. -/
private theorem diagonalInFlatBasis_posSemidef {M : ℕ} (W : Matrix (Fin M) (Fin M) ℂ)
    {f : Fin M → ℝ} (hf : ∀ i, 0 ≤ f i) : (diagonalInFlatBasis W f).PosSemidef := by
  refine (Matrix.posSemidef_diagonal_iff.mpr ?_).mul_mul_conjTranspose_same W
  intro i
  exact RCLike.ofReal_nonneg.mpr (hf i)

/-- Each diagonal entry is the mean of the input values when the basis is flat. -/
private theorem diagonalInFlatBasis_diagonal {M : ℕ} {W : Matrix (Fin M) (Fin M) ℂ}
    (hFlat : ∀ a i, star (W a i) * W a i = 1 / (M : ℂ)) (f : Fin M → ℝ) (a : Fin M) :
    diagonalInFlatBasis W f a a = (((∑ i, f i) / (M : ℝ) : ℝ) : ℂ) := by
  unfold diagonalInFlatBasis
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.mul_diagonal]
  have hterm (i : Fin M) :
      W a i * (f i : ℂ) * star (W a i) = ((f i / (M : ℝ) : ℝ) : ℂ) := by
    calc
      _ = (f i : ℂ) * (star (W a i) * W a i) := by ring
      _ = _ := by rw [hFlat a i]; push_cast; ring
  simp_rw [hterm]
  rw [← Complex.ofReal_sum, ← Finset.sum_div]

private noncomputable def diagonalInWalshBasis (f : Fin 8 → ℝ) :
    Matrix (Fin 8) (Fin 8) ℂ :=
  flatWalsh * Matrix.diagonal (fun i => (f i : ℂ)) * flatWalshᴴ

/-- Multiplication of the three-bit Walsh diagonals is pointwise. -/
private theorem diagonalInWalshBasis_mul (f g : Fin 8 → ℝ) :
    diagonalInWalshBasis f * diagonalInWalshBasis g = diagonalInWalshBasis (fun i => f i * g i) :=
  diagonalInFlatBasis_mul flatWalsh_adjoint_mul f g

/-- The three-bit Walsh diagonal of the constant one is the identity. -/
private theorem diagonalInWalshBasis_one : diagonalInWalshBasis (fun _ => 1) = 1 :=
  diagonalInFlatBasis_one flatWalsh_mul_adjoint

/-- A nonnegative three-bit Walsh diagonal is positive semidefinite. -/
private theorem diagonalInWalshBasis_posSemidef {f : Fin 8 → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (diagonalInWalshBasis f).PosSemidef :=
  diagonalInFlatBasis_posSemidef flatWalsh hf

/-- The three-bit Walsh diagonal has constant computational-basis diagonal entries. -/
private theorem diagonalInWalshBasis_diagonal (f : Fin 8 → ℝ) (a : Fin 8) :
    diagonalInWalshBasis f a a = (((∑ i, f i) / 8 : ℝ) : ℂ) := by
  change diagonalInFlatBasis flatWalsh f a a = _
  simpa only [Nat.cast_ofNat] using diagonalInFlatBasis_diagonal flatWalsh_entry_norm f a

/-- Realizes the square-root readout by a unitary and a measurement of the data label. -/
private theorem squareRoot_readout_unitary {M : ℕ} (B : Matrix (Fin (M * 2)) (Fin M) ℂ)
    (S T : Matrix (Fin M) (Fin M) ℂ) (hT : T.IsHermitian)
    (hG : S * S = Bᴴ * B) (hST : S * T = 1) (hTS : T * S = 1)
    (d : ℝ) (hdiag : ∀ a, S a a = (d : ℂ)) :
    ∃ U : Matrix (Fin (M * 2)) (Fin (M * 2)) ℂ, U ∈ Matrix.unitaryGroup _ _ ∧
      ∀ a : Fin M, (∑ b : Fin 2, Complex.normSq ((U * B) (finProdFinEquiv (a, b)) a)) = d ^ 2 := by
  let V := B * T
  let embed (a : Fin M) : Fin (M * 2) := finProdFinEquiv (a, (0 : Fin 2))
  have hEmbed : Function.Injective embed := by
    intro a b h
    exact congrArg Prod.fst (finProdFinEquiv.injective h)
  have hV : Vᴴ * V = 1 := by
    calc
      _ = T * (Bᴴ * B) * T := by
        simp only [V, Matrix.conjTranspose_mul, hT.eq, Matrix.mul_assoc]
      _ = (T * S) * (S * T) := by rw [← hG]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hTS, hST, Matrix.one_mul]
  have hVS : V * S = B := by dsimp [V]; rw [Matrix.mul_assoc, hTS, Matrix.mul_one]
  obtain ⟨Q, hQ, hQright, hcols⟩ :=
    Qatlib.Foundations.MatrixGeometry.State.exists_unitary_extend_cols V embed hEmbed hV
  have hQunit : Qᴴ ∈ Matrix.unitaryGroup (Fin (M * 2)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact hQright
  refine ⟨Qᴴ, hQunit, ?_⟩
  intro a
  have hmap : Qᴴ * B = (Qᴴ * V) * S := by rw [Matrix.mul_assoc, hVS]
  have hcoeff (p : Fin (M * 2)) (j : Fin M) :
      (Qᴴ * V) p j = if p = embed j then 1 else 0 := by
    calc
      _ = (Qᴴ * Q) p (embed j) := by simp only [Matrix.mul_apply, hcols]
      _ = _ := by rw [hQ, Matrix.one_apply]
  have hzero : (Qᴴ * B) (finProdFinEquiv (a, (0 : Fin 2))) a = S a a := by
    change (Qᴴ * B) (embed a) a = S a a
    rw [hmap, Matrix.mul_apply]
    simp_rw [hcoeff, hEmbed.eq_iff]
    rw [Finset.sum_eq_single a]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have hone : (Qᴴ * B) (finProdFinEquiv (a, (1 : Fin 2))) a = 0 := by
    rw [hmap, Matrix.mul_apply]
    simp_rw [hcoeff]
    apply Finset.sum_eq_zero
    intro j _
    have hne : finProdFinEquiv (a, (1 : Fin 2)) ≠ embed j := by
      intro h
      have hh := congrArg Prod.snd (finProdFinEquiv.injective h)
      exact (by decide : (1 : Fin 2) ≠ 0) hh
    simp [hne]
  simp [Fin.sum_univ_two, hzero, hone, hdiag, Complex.normSq_ofReal, pow_two]

private theorem distanceOne_attainment_witness :
    ∃ (ψ : Fin 2 → ℂ) (X : Fin 8 → Matrix (Fin 16) (Fin 16) ℂ)
      (U : Matrix (Fin 16) (Fin 16) ℂ),
      Normalized ψ ∧ IsMeasurement X ∧
        measurementSuccess (threeBitBinaryQueryMatrix 2 ψ) X = 4 / 5 ∧
        U ∈ Matrix.unitaryGroup (Fin 16) ℂ ∧
        (1 / (8 : ℝ)) * (∑ a : Fin 8, ∑ b : Fin 2,
          Complex.normSq ((U * threeBitBinaryQueryMatrix 2 ψ) (finProdFinEquiv (a, b)) a)) =
          4 / 5 := by
  let s := Real.sqrt (1 / 5 : ℝ)
  let σ (i : Fin 8) := (s / 2) * (distanceOneWeight i : ℝ)
  let d := 2 * s
  let B := threeBitBinaryQueryMatrix 2 distanceOneResponse
  let S := diagonalInWalshBasis σ
  let T := diagonalInWalshBasis (fun i => (σ i)⁻¹)
  have hs : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hσ (i : Fin 8) : 0 < σ i := by
    have hi : 0 < distanceOneWeight i := by
      unfold distanceOneWeight
      split_ifs <;> decide
    exact mul_pos (div_pos hs (by norm_num)) (by exact_mod_cast hi)
  have hEig (i : Fin 8) : binaryGramEigenvalue 2 (9 / 10) i = (σ i) ^ 2 := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) (distanceOne_eigenvalues i)
    have h' :
        (if i = 0 then (64 : ℝ) else 0) + 9 * (walshMultiplier 2 i : ℝ) ^ 2 =
          4 * (distanceOneWeight i : ℝ) ^ 2 := by
      by_cases hi : i = 0
      · simpa [hi] using h
      · simpa [hi] using h
    unfold binaryGramEigenvalue
    dsimp [σ, s]
    rw [mul_pow, div_pow, fifth_sqrt_sq]
    by_cases hi : i = 0 <;> simp [hi] at h' ⊢ <;> linarith
  have hG' := binary_query_walsh_gram 2 distanceOneResponse distanceOneResponse_normalized
    (9 / 10) distanceOneResponse_parameter
  have hG : Bᴴ * B = diagonalInWalshBasis (fun i => σ i * σ i) := by
    calc
      _ = (flatWalsh * flatWalshᴴ) * (Bᴴ * B) * (flatWalsh * flatWalshᴴ) := by
        rw [flatWalsh_mul_adjoint, Matrix.one_mul, Matrix.mul_one]
      _ = flatWalsh * ((B * flatWalsh)ᴴ * (B * flatWalsh)) * flatWalshᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by
        change flatWalsh * ((threeBitBinaryQueryMatrix 2 distanceOneResponse * flatWalsh)ᴴ *
          (threeBitBinaryQueryMatrix 2 distanceOneResponse * flatWalsh)) * flatWalshᴴ = _
        rw [hG']
        simp only [diagonalInWalshBasis, hEig, pow_two]
  have hST : S * T = 1 := by
    dsimp only [S, T]
    rw [diagonalInWalshBasis_mul]
    simp_rw [mul_inv_cancel₀ (hσ _).ne']
    exact diagonalInWalshBasis_one
  have hTS : T * S = 1 := by
    dsimp only [S, T]
    rw [diagonalInWalshBasis_mul]
    simp_rw [inv_mul_cancel₀ (hσ _).ne']
    exact diagonalInWalshBasis_one
  have hsum : (∑ i : Fin 8, σ i) = 16 * s := by
    have hNat : (∑ i : Fin 8, distanceOneWeight i) = 32 := by decide
    have hReal : ∑ i : Fin 8, (distanceOneWeight i : ℝ) = 32 := by exact_mod_cast hNat
    simp only [σ, ← Finset.mul_sum, hReal]
    ring
  have hdiag (a : Fin 8) : S a a = (d : ℂ) := by
    dsimp only [S]
    rw [diagonalInWalshBasis_diagonal, hsum]
    congr 1
    dsimp [d]
    ring
  have hSS : S * S = Bᴴ * B := by
    rw [show S * S = diagonalInWalshBasis σ * diagonalInWalshBasis σ from rfl,
      diagonalInWalshBasis_mul, hG]
  have hTherm : T.IsHermitian :=
    (diagonalInWalshBasis_posSemidef (fun i => inv_nonneg.mpr (hσ i).le)).isHermitian
  obtain ⟨X, hX, hprob, _⟩ := squareRoot_measurement_optimal (by decide) B S T
    (diagonalInWalshBasis_posSemidef (fun i => (hσ i).le)) hTherm hSS hST hTS d
    (by dsimp [d]; positivity) hdiag
  obtain ⟨U, hU, hReadout⟩ := squareRoot_readout_unitary B S T hTherm hSS hST hTS d hdiag
  refine ⟨distanceOneResponse, X, U, distanceOneResponse_normalized, hX, ?_, hU, ?_⟩
  · change measurementSuccess B X = _
    rw [hprob]
    simp_rw [hdiag, ← Complex.ofReal_pow, Complex.ofReal_re]
    norm_num [d, s, mul_pow, fifth_sqrt_sq]
  · change (1 / (8 : ℝ)) * (∑ a : Fin 8, ∑ b : Fin 2,
      Complex.normSq ((U * B) (finProdFinEquiv (a, b)) a)) = 4 / 5
    simp_rw [hReadout]
    norm_num [d, s, mul_pow, fifth_sqrt_sq]

/-- The source permutation that swaps only at distance one attains `4/5` for the
uniform prior, using a normalized response proportional to `(2,-1)`. -/
theorem distanceOne_measurement_attains :
    ∃ (ψ : Fin 2 → ℂ) (X : Fin 8 → Matrix (Fin 16) (Fin 16) ℂ),
      Normalized ψ ∧ IsMeasurement X ∧
        measurementSuccess (threeBitBinaryQueryMatrix 2 ψ) X = 4 / 5 := by
  obtain ⟨ψ, X, _, hψ, hX, hprob, _, _⟩ := distanceOne_attainment_witness
  exact ⟨ψ, X, hψ, hX, hprob⟩

/-- The distance-one strategy attains `4/5` using the final unitary and data-register
measurement of [MeyerPommersheim2009], Eq. (2.1), with the uniform-prior normalization. -/
theorem distanceOne_projective_attains :
    ∃ (ψ : Fin 2 → ℂ) (U : Matrix (Fin 16) (Fin 16) ℂ),
      Normalized ψ ∧ U ∈ Matrix.unitaryGroup (Fin 16) ℂ ∧
        (1 / (8 : ℝ)) * (∑ a : Fin 8, ∑ b : Fin 2,
          Complex.normSq ((U * threeBitBinaryQueryMatrix 2 ψ) (finProdFinEquiv (a, b)) a)) =
          4 / 5 := by
  obtain ⟨ψ, _, U, hψ, _, _, hU, hprob⟩ := distanceOne_attainment_witness
  exact ⟨ψ, U, hψ, hU, hprob⟩

section FiveBitBinary

/-- The five binary digits of a computational basis label. -/
def fiveBitWord (a : Fin 32) : Word 5 := fun j => if a.val.testBit j.val then 1 else 0

/-- The thirty-two basis labels enumerate the five-bit words. -/
theorem fiveBitWord_bijective : Function.Bijective fiveBitWord := by
  apply (Fintype.bijective_iff_injective_and_card fiveBitWord).2
  constructor
  · change ∀ a b : Fin 32, fiveBitWord a = fiveBitWord b → a = b
    decide
  · have h := natCard_word 5
    rw [Nat.card_eq_fintype_card] at h
    rw [h]
    decide

/-- Reindexes the five-bit data basis by consecutive natural labels. -/
private noncomputable def fiveBitWordEquiv : Fin 32 ≃ Word 5 :=
  Equiv.ofBijective fiveBitWord fiveBitWord_bijective

/-- The zero basis label represents the zero word. -/
private theorem fiveBitWord_zero : fiveBitWord 0 = 0 := by
  funext j
  simp [fiveBitWord]

/-- Returns the Hamming weight of a five-bit basis label. -/
private def fiveBitWeight (a : Fin 32) : Fin 6 :=
  ⟨wt (fiveBitWord a), Nat.lt_succ_of_le (wt_le _)⟩

/-- A six-bit response mask specifies all swaps of a five-bit Hamming oracle. -/
def fiveBitResponseMask (code : Fin 64) (d : Fin 6) : ZMod 2 :=
  if code.val.testBit d.val then 1 else 0

set_option maxRecDepth 4096 in
/-- The sixty-four masks include every binary response rule on the six distances. -/
theorem fiveBitResponseMask_surjective : Function.Surjective fiveBitResponseMask := by
  change ∀ rule : Fin 6 → ZMod 2, ∃ code : Fin 64, fiveBitResponseMask code = rule
  decide

/-- The source Boolean answer for the five-bit query and hidden basis labels. -/
def fiveBitQueryAnswer (code : Fin 64) (a x : Fin 32) : ZMod 2 :=
  fiveBitResponseMask code
    ⟨Qatlib.Papers.HammingDist09.MainResults.dist (fiveBitWord a) (fiveBitWord x),
      Nat.lt_succ_of_le (dist_le (fiveBitWord a) (fiveBitWord x))⟩

/-- The source equal-superposition query matrix for a five-bit binary Hamming oracle. -/
noncomputable def fiveBitBinaryQueryMatrix (code : Fin 64) (ψ : Fin 2 → ℂ) :
    Matrix (Fin 64) (Fin 32) ℂ :=
  Matrix.of fun j a => queryState (fiveBitQueryAnswer code) (swapResponse ψ)
    (Real.sqrt (1 / 32 : ℝ) : ℂ) a (finProdFinEquiv.symm j)

/-- The action of a binary response permutation on the antisymmetric component. -/
private def swapSign (y : ZMod 2) : ℤ := if y = 0 then 1 else -1

/-- The sign of a five-bit query response on the antisymmetric component. -/
private def fiveBitSign (code : Fin 64) (x a : Fin 32) : ℤ :=
  swapSign (fiveBitQueryAnswer code a x)

/-- The unnormalized Walsh character on the five-bit basis. -/
private def rawFiveWalsh (x w : Fin 32) : ℤ :=
  (-1 : ℤ) ^ (dot (fiveBitWord x) (fiveBitWord w)).val

/-- The distance-shell sums of the five-bit Walsh characters. -/
private def fiveKrawtchouk : Fin 6 → Fin 6 → ℤ :=
  ![![1, 5, 10, 10, 5, 1], ![1, 3, 2, -2, -3, -1], ![1, 1, -2, -2, 1, 1],
    ![1, -1, -2, 2, 1, -1], ![1, -3, 2, 2, -3, 1], ![1, -5, 10, -10, 5, -1]]

/-- The number of five-bit words of each Hamming weight. -/
private def fiveMultiplicity (i : Fin 6) : ℕ := ![1, 5, 10, 10, 5, 1] i

/-- The weight fibers have the binomial cardinalities used in the certificate. -/
private theorem five_weight_fiber (d : Fin 6) :
    (Finset.univ.filter (fun a : Fin 32 => fiveBitWeight a = d)).card = fiveMultiplicity d := by
  have h : ∀ d : Fin 6,
      (Finset.univ.filter (fun a : Fin 32 => fiveBitWeight a = d)).card = fiveMultiplicity d := by decide
  exact h d

/-- Weight zero occurs precisely at the zero basis label. -/
private theorem five_weight_zero (a : Fin 32) : fiveBitWeight a = 0 ↔ a = 0 := by
  have h : ∀ a : Fin 32, fiveBitWeight a = 0 ↔ a = 0 := by decide
  exact h a

/-- Verifies the signed shell sum of every Walsh character. -/
private theorem five_shell_transform (w : Fin 32) (d : Fin 6) :
    (∑ x : Fin 32, if fiveBitWeight x = d then rawFiveWalsh x w else 0) =
      fiveKrawtchouk (fiveBitWeight w) d := by
  have h : ∀ w : Fin 32, ∀ d : Fin 6,
      (∑ x : Fin 32, if fiveBitWeight x = d then rawFiveWalsh x w else 0) =
        fiveKrawtchouk (fiveBitWeight w) d := by decide
  exact h w d

/-- The Walsh multiplier of a radial sign rule, by frequency weight. -/
private def fiveBitMultiplier (code : Fin 64) (j : Fin 6) : ℤ :=
  ∑ d : Fin 6, swapSign (fiveBitResponseMask code d) * fiveKrawtchouk j d

/-- The identity response rule is supported at zero frequency. -/
private theorem fiveBitMultiplier_zero (j : Fin 6) :
    fiveBitMultiplier 0 j = if j = 0 then 32 else 0 := by
  have h : ∀ j : Fin 6, fiveBitMultiplier 0 j = if j = 0 then 32 else 0 := by decide
  exact h j

/-- At the zero query label, the sign depends on the hidden word weight. -/
private theorem fiveBitSign_at_zero (code : Fin 64) (x : Fin 32) :
    fiveBitSign code x 0 = swapSign (fiveBitResponseMask code (fiveBitWeight x)) := by
  unfold fiveBitSign fiveBitQueryAnswer fiveBitWeight
  congr 2
  apply Fin.ext
  change Qatlib.Papers.HammingDist09.MainResults.dist (fiveBitWord 0) (fiveBitWord x) =
    wt (fiveBitWord x)
  rw [dist_eq_wt_add, fiveBitWord_zero, zero_add]

/-- The Walsh transform of the sign rule at zero is its shell multiplier. -/
private theorem five_full_transform (code : Fin 64) (w : Fin 32) :
    (∑ x : Fin 32, fiveBitSign code x 0 * rawFiveWalsh x w) =
      fiveBitMultiplier code (fiveBitWeight w) := by
  rw [fiveBitMultiplier]
  simp_rw [← five_shell_transform, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [mul_ite, mul_zero]
  simp [fiveBitSign_at_zero, eq_comm]

/-- Translation of five-bit basis labels by a fixed word. -/
private noncomputable def fiveBitShift (x : Fin 32) : Fin 32 ≃ Fin 32 :=
  (fiveBitWordEquiv.trans (Equiv.addRight (fiveBitWord x))).trans fiveBitWordEquiv.symm

/-- The reindexed translation acts by word addition. -/
private theorem fiveBitShift_apply (x a : Fin 32) :
    fiveBitWord (fiveBitShift x a) = fiveBitWord a + fiveBitWord x := by
  change fiveBitWordEquiv (fiveBitShift x a) = _
  simp [fiveBitShift, fiveBitWordEquiv]

/-- A translated hidden word reduces the radial sign to a query at zero. -/
private theorem fiveBitSign_shift (code : Fin 64) (x a : Fin 32) :
    fiveBitSign code x a = fiveBitSign code (fiveBitShift x a) 0 := by
  rw [fiveBitSign_at_zero]
  unfold fiveBitSign fiveBitQueryAnswer fiveBitWeight
  congr 2
  apply Fin.ext
  change Qatlib.Papers.HammingDist09.MainResults.dist (fiveBitWord a) (fiveBitWord x) =
    wt (fiveBitWord (fiveBitShift x a))
  rw [dist_eq_wt_add, fiveBitShift_apply]

/-- Walsh characters multiply under translations of five-bit labels. -/
private theorem five_character_shift (x a w : Fin 32) :
    (rawFiveWalsh (fiveBitShift x a) w : ℂ) =
      (rawFiveWalsh a w : ℂ) * (rawFiveWalsh x w : ℂ) := by
  simp only [rawFiveWalsh, Int.cast_pow, Int.cast_neg, Int.cast_one, fiveBitShift_apply]
  exact (neg_one_pow_dot_add (fiveBitWord a) (fiveBitWord x) (fiveBitWord w)).symm

/-- The square of a real Walsh character is one. -/
private theorem five_character_square (x w : Fin 32) :
    (rawFiveWalsh x w : ℂ) * (rawFiveWalsh x w : ℂ) = 1 := by
  unfold rawFiveWalsh
  rcases zmod2_eq_zero_or_one (dot (fiveBitWord x) (fiveBitWord w)) with h | h <;>
    norm_num [h, zmod2_val_zero, zmod2_val_one]

/-- Each unnormalized character is an eigenvector of the sign rule. -/
private theorem five_rawWalsh_diagonalizes (code : Fin 64) (x w : Fin 32) :
    (∑ a : Fin 32, (fiveBitSign code x a : ℂ) * (rawFiveWalsh a w : ℂ)) =
      (rawFiveWalsh x w : ℂ) * (fiveBitMultiplier code (fiveBitWeight w) : ℂ) := by
  calc
    _ = ∑ a : Fin 32, ((fiveBitSign code (fiveBitShift x a) 0 : ℂ) *
          (rawFiveWalsh (fiveBitShift x a) w : ℂ)) * (rawFiveWalsh x w : ℂ) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [fiveBitSign_shift code x a, five_character_shift, mul_assoc,
        mul_assoc, five_character_square, mul_one]
    _ = ∑ a : Fin 32, ((fiveBitSign code a 0 : ℂ) * (rawFiveWalsh a w : ℂ)) *
          (rawFiveWalsh x w : ℂ) := (fiveBitShift x).sum_comp
            (fun a : Fin 32 => ((fiveBitSign code a 0 : ℂ) * (rawFiveWalsh a w : ℂ)) *
              (rawFiveWalsh x w : ℂ))
    _ = _ := by
      rw [← Finset.sum_mul, mul_comm, show (∑ a : Fin 32, (fiveBitSign code a 0 : ℂ) *
          (rawFiveWalsh a w : ℂ)) =
          ((∑ a : Fin 32, fiveBitSign code a 0 * rawFiveWalsh a w : ℤ) : ℂ) by
        push_cast
        rfl, five_full_transform]

/-- The public five-bit Walsh gate in the consecutive basis labels. -/
private noncomputable def fiveWalsh : Matrix (Fin 32) (Fin 32) ℂ :=
  Matrix.reindex fiveBitWordEquiv.symm fiveBitWordEquiv.symm (walshGate 5)

/-- Entries of the reindexed Walsh gate are normalized characters. -/
private theorem fiveWalsh_apply (x w : Fin 32) :
    fiveWalsh x w = walshScale 5 * (rawFiveWalsh x w : ℂ) := by
  change walshScale 5 * (-1 : ℂ) ^ (dot (fiveBitWord x) (fiveBitWord w)).val = _
  simp [rawFiveWalsh]

/-- The reindexed Walsh columns are orthonormal. -/
private theorem fiveWalsh_adjoint_mul : fiveWalshᴴ * fiveWalsh = 1 := by
  have h := (Qatlib.Concepts.GateVocabulary.GateVocab.relabelGate_mem_unitaryGroup
    fiveBitWordEquiv.symm (walshGate 5)).2 (walshGate_unitary 5)
  have h' := Matrix.mem_unitaryGroup_iff'.mp h
  simpa only [fiveWalsh, Qatlib.Foundations.PureStateMath.BornBridge.relabelGate,
    Matrix.star_eq_conjTranspose] using h'

/-- The reindexed Walsh rows are orthonormal. -/
private theorem fiveWalsh_mul_adjoint : fiveWalsh * fiveWalshᴴ = 1 :=
  mul_eq_one_comm.mp fiveWalsh_adjoint_mul

/-- Every five-bit Walsh entry has squared norm one over thirty-two. -/
private theorem fiveWalsh_entry_norm (a i : Fin 32) :
    star (fiveWalsh a i) * fiveWalsh a i = 1 / (32 : ℂ) := by
  have hs : star (walshScale 5) * walshScale 5 = 1 / (32 : ℂ) := by
    have h : star (Real.sqrt (32 : ℝ) : ℂ) * (Real.sqrt (32 : ℝ) : ℂ) = (32 : ℂ) :=
      sqrtCast_star_mul (by norm_num)
    unfold walshScale
    norm_num only [show (2 : ℝ) ^ 5 = 32 by norm_num]
    rw [star_inv₀, ← mul_inv, h, one_div]
  rw [fiveWalsh_apply, star_mul, star_intCast]
  calc
    _ = (star (walshScale 5) * walshScale 5) *
          ((rawFiveWalsh a i : ℂ) * (rawFiveWalsh a i : ℂ)) := by ring
    _ = _ := by rw [hs, five_character_square, mul_one]

/-- The radial sign rule as a matrix on query and hidden basis labels. -/
private noncomputable def fiveSignMatrix (code : Fin 64) : Matrix (Fin 32) (Fin 32) ℂ :=
  Matrix.of fun x a => (fiveBitSign code x a : ℂ)

/-- The Walsh basis diagonalizes the sign matrix. -/
private theorem fiveSignMatrix_mul_walsh (code : Fin 64) :
    fiveSignMatrix code * fiveWalsh =
      fiveWalsh * Matrix.diagonal (fun w => (fiveBitMultiplier code (fiveBitWeight w) : ℂ)) := by
  ext x w
  rw [Matrix.mul_apply, Matrix.mul_diagonal, fiveWalsh_apply]
  simp only [fiveSignMatrix, Matrix.of_apply, fiveWalsh_apply]
  simp_rw [show ∀ a : Fin 32, (fiveBitSign code x a : ℂ) *
      (walshScale 5 * (rawFiveWalsh a w : ℂ)) =
      walshScale 5 * ((fiveBitSign code x a : ℂ) * (rawFiveWalsh a w : ℂ)) by
    intro a
    ring]
  rw [← Finset.mul_sum, five_rawWalsh_diagonalizes, mul_assoc]

/-- The identity response rule gives the constant-one sign matrix. -/
private theorem fiveSignMatrix_zero_apply (a b : Fin 32) : fiveSignMatrix 0 a b = 1 := by
  simp [fiveSignMatrix, fiveBitSign, swapSign, fiveBitQueryAnswer, fiveBitResponseMask]

/-- The squared amplitude of one label in the uniform five-bit query. -/
private theorem five_amplitude_square :
    star (Real.sqrt (1 / 32 : ℝ) : ℂ) * (Real.sqrt (1 / 32 : ℝ) : ℂ) = 1 / 32 := by
  have h := sqrtCast_star_mul (by norm_num : (0 : ℝ) ≤ 1 / 32)
  norm_num at h ⊢
  exact h

/-- Splits the source Gram matrix into symmetric and antisymmetric response contributions. -/
private theorem five_binary_query_gram (code : Fin 64) (ψ : Fin 2 → ℂ) (hψ : Normalized ψ)
    (t : ℝ) (ht : t = Complex.normSq (ψ 0 - ψ 1) / 2) :
    (fiveBitBinaryQueryMatrix code ψ)ᴴ * fiveBitBinaryQueryMatrix code ψ =
      ((1 - t : ℝ) : ℂ) • (fiveSignMatrix 0) +
        ((t / 32 : ℝ) : ℂ) • ((fiveSignMatrix code)ᴴ * fiveSignMatrix code) := by
  ext a b
  let amplitude : ℂ := Real.sqrt (1 / 32 : ℝ)
  let state := queryState (fiveBitQueryAnswer code) (swapResponse ψ) amplitude
  have hlabel :
      ((fiveBitBinaryQueryMatrix code ψ)ᴴ * fiveBitBinaryQueryMatrix code ψ) a b =
        star (state a) ⬝ᵥ state b := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fiveBitBinaryQueryMatrix,
      Matrix.of_apply, dotProduct, Pi.star_apply]
    exact finProdFinEquiv.symm.sum_comp (fun j => star (state a j) * state b j)
  have hscale : star amplitude * amplitude = (Fintype.card (Fin 32) : ℂ)⁻¹ := by
    simpa [amplitude] using five_amplitude_square
  rw [hlabel, queryState_gram _ _ _ hscale]
  have hcoeff (x : Fin 32) :
      star (swapResponse ψ (fiveBitQueryAnswer code a x)) ⬝ᵥ
          swapResponse ψ (fiveBitQueryAnswer code b x) =
        ((1 - t : ℝ) : ℂ) +
          (t : ℂ) * ((fiveBitSign code x a * fiveBitSign code x b : ℤ) : ℂ) := by
    rcases zmod2_eq_zero_or_one (fiveBitQueryAnswer code a x) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (fiveBitQueryAnswer code b x) with hb | hb
    · simp [fiveBitSign, swapSign, ha, hb, swapResponse_norm ψ hψ]
    · have h01 : (0 : ZMod 2) ≠ 1 := by decide
      simp [fiveBitSign, swapSign, ha, hb, swapResponse_cross ψ hψ _ _ h01, ht]
      ring
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp [fiveBitSign, swapSign, ha, hb, swapResponse_cross ψ hψ _ _ h10, ht]
      ring
    · simp [fiveBitSign, swapSign, ha, hb, swapResponse_norm ψ hψ]
  simp_rw [hcoeff]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [fiveSignMatrix_zero_apply, mul_one]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fiveSignMatrix, Matrix.of_apply, star_intCast,
    Int.cast_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  push_cast
  ring

/-- The source Gram eigenvalue indexed by its Walsh frequency. -/
private noncomputable def fiveBinaryGramEigenvalue (code : Fin 64) (t : ℝ) (i : Fin 32) : ℝ :=
  (if i = 0 then 32 * (1 - t) else 0) + t * (fiveBitMultiplier code (fiveBitWeight i) : ℝ) ^ 2 / 32

/-- Computes the actual source query Gram matrix in the Walsh basis. -/
private theorem five_binary_query_walsh_gram (code : Fin 64) (ψ : Fin 2 → ℂ) (hψ : Normalized ψ)
    (t : ℝ) (ht : t = Complex.normSq (ψ 0 - ψ 1) / 2) :
    (fiveBitBinaryQueryMatrix code ψ * fiveWalsh)ᴴ *
        (fiveBitBinaryQueryMatrix code ψ * fiveWalsh) =
      Matrix.diagonal (fun i => (fiveBinaryGramEigenvalue code t i : ℂ)) := by
  let B := fiveBitBinaryQueryMatrix code ψ
  have hdiag (p : Fin 64) :
      fiveWalshᴴ * fiveSignMatrix p * fiveWalsh =
        Matrix.diagonal (fun w => (fiveBitMultiplier p (fiveBitWeight w) : ℂ)) := by
    rw [Matrix.mul_assoc, fiveSignMatrix_mul_walsh, ← Matrix.mul_assoc,
      fiveWalsh_adjoint_mul, Matrix.one_mul]
  have hsq :
      fiveWalshᴴ * ((fiveSignMatrix code)ᴴ * fiveSignMatrix code) * fiveWalsh =
        Matrix.diagonal (fun w => (fiveBitMultiplier code (fiveBitWeight w) : ℂ) ^ 2) := by
    calc
      _ = (fiveSignMatrix code * fiveWalsh)ᴴ * (fiveSignMatrix code * fiveWalsh) := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by
        rw [fiveSignMatrix_mul_walsh, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
        have hstar : star (fun i : Fin 32 => (fiveBitMultiplier code (fiveBitWeight i) : ℂ)) =
            fun i => (fiveBitMultiplier code (fiveBitWeight i) : ℂ) := by
          funext i
          simp
        rw [hstar]
        calc
          _ = (Matrix.diagonal (fun i => (fiveBitMultiplier code (fiveBitWeight i) : ℂ))) *
              (fiveWalshᴴ * fiveWalsh) * (Matrix.diagonal (fun i => (fiveBitMultiplier code (fiveBitWeight i) : ℂ))) := by
            simp only [Matrix.mul_assoc]
          _ = _ := by
            rw [fiveWalsh_adjoint_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            simp only [pow_two]
  change (B * fiveWalsh)ᴴ * (B * fiveWalsh) = _
  calc
    _ = fiveWalshᴴ * (Bᴴ * B) * fiveWalsh := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = ((1 - t : ℝ) : ℂ) • (fiveWalshᴴ * fiveSignMatrix 0 * fiveWalsh) +
        ((t / 32 : ℝ) : ℂ) • (fiveWalshᴴ * ((fiveSignMatrix code)ᴴ * fiveSignMatrix code) * fiveWalsh) := by
      rw [show Bᴴ * B = _ from five_binary_query_gram code ψ hψ t ht]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = _ := by
      rw [hdiag 0, hsq, ← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.diagonal_add]
      congr 1
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [fiveBitMultiplier_zero]
      by_cases hi : i = 0 <;> simp [fiveBinaryGramEigenvalue, five_weight_zero, hi] <;> ring

/-- Groups a radial sum on basis labels by the six Walsh frequency weights. -/
private theorem sum_fiveBitWeight {A : Type*} [AddCommMonoid A] (f : Fin 6 → A) :
    (∑ i : Fin 32, f (fiveBitWeight i)) = ∑ j : Fin 6, fiveMultiplicity j • f j := by
  rw [← Finset.sum_fiberwise' Finset.univ fiveBitWeight f]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_const, five_weight_fiber]

/-- The magnitude of a signed Walsh multiplier as a natural number. -/
private def fiveSpecAbs (code : Fin 64) (j : Fin 6) : ℕ :=
  (fiveBitMultiplier code j).natAbs

/-- The decrease of the zero-frequency eigenvalue after scaling by thirty-two. -/
private def fiveSpectralDrop (code : Fin 64) : ℕ := 1024 - fiveSpecAbs code 0 ^ 2

/-- The weighted absolute sum of the nonzero-frequency multipliers. -/
private def fiveSpectralTail (code : Fin 64) : ℕ :=
  ∑ j : Fin 6, if j = 0 then 0 else fiveMultiplicity j * fiveSpecAbs code j

/-- Integer dual weights proposed from the spectral drop and the weighted absolute tail. -/
private def fiveBaseWeight (code : Fin 64) (j : Fin 6) : ℕ :=
  let gap := fiveSpectralDrop code
  let tail := fiveSpectralTail code
  if gap = 0 then
    if j = 0 then 1 else 0
  else if 1024 * tail ^ 2 ≤ gap * (gap + tail ^ 2) then
    if j = 0 then gap else tail * fiveSpecAbs code j
  else fiveSpecAbs code j

/-- Scales the proposed weights and assigns positive weight even to a zero eigenvalue. -/
private def fiveCertificateWeight (code : Fin 64) (j : Fin 6) : ℕ :=
  let b := fiveBaseWeight code j
  if b = 0 then 1 else 2 * b

private theorem fiveCertificateWeight_pos (code : Fin 64) (j : Fin 6) :
    0 < fiveCertificateWeight code j := by
  dsimp only [fiveCertificateWeight]
  split
  · decide
  · omega

/-- The total certificate weight, counted with shell multiplicities. -/
private def fiveWeightsTotal (code : Fin 64) : ℕ :=
  ∑ j : Fin 6, fiveMultiplicity j * fiveCertificateWeight code j

/-- A common denominator for the reciprocals of the six weights. -/
private def fiveDenominator (code : Fin 64) : ℕ :=
  ∏ j : Fin 6, fiveCertificateWeight code j

/-- The common-denominator numerator of one reciprocal weight. -/
private def fiveReciprocalNumerator (code : Fin 64) (j : Fin 6) : ℕ :=
  ∏ k ∈ Finset.univ.erase j, fiveCertificateWeight code k

/-- Multiplying a reciprocal numerator by its weight gives the common denominator. -/
private theorem five_denominator_product (code : Fin 64) (j : Fin 6) :
    fiveCertificateWeight code j * fiveReciprocalNumerator code j = fiveDenominator code := by
  exact Finset.mul_prod_erase Finset.univ (fiveCertificateWeight code) (Finset.mem_univ j)

/-- The common denominator of the certificate is positive. -/
private theorem five_denominator_pos (code : Fin 64) : 0 < fiveDenominator code :=
  Finset.prod_pos (fun j _ => fiveCertificateWeight_pos code j)

/-- The common-denominator numerator of the reciprocal-weighted squared spectrum. -/
private def fiveWeightedSquareSum (code : Fin 64) : ℕ :=
  ∑ j : Fin 6, fiveMultiplicity j * fiveSpecAbs code j ^ 2 * fiveReciprocalNumerator code j

/-- Verifies the dual bound for the symmetric response endpoint in every mask. -/
private theorem five_integer_endpoint_zero (code : Fin 64) :
    68 * fiveWeightsTotal code ≤ 49 * 32 * fiveCertificateWeight code 0 := by
  have h : ∀ code : Fin 64,
      68 * fiveWeightsTotal code ≤ 49 * 32 * fiveCertificateWeight code 0 := by decide
  exact h code

/-- Verifies the dual bound for the antisymmetric response endpoint in every mask. -/
private theorem five_integer_endpoint_one (code : Fin 64) :
    68 * fiveWeightsTotal code * fiveWeightedSquareSum code ≤ 49 * 32768 * fiveDenominator code := by
  have h : ∀ code : Fin 64,
      68 * fiveWeightsTotal code * fiveWeightedSquareSum code ≤ 49 * 32768 * fiveDenominator code := by
    decide
  exact h code

/-- The squared real multiplier is unchanged by taking its integer absolute value. -/
private theorem fiveSpecAbs_cast_sq (code : Fin 64) (j : Fin 6) :
    (fiveSpecAbs code j : ℝ) ^ 2 = (fiveBitMultiplier code j : ℝ) ^ 2 := by
  simp [fiveSpecAbs, Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-- Converts the cleared integer inequality into the real dual bound. -/
private theorem five_endpoint_one_of_integer_bound (total numerator denominator : ℕ)
    (hd : 0 < denominator)
    (h : 68 * total * numerator ≤ 49 * 32768 * denominator) :
    (total : ℝ) / 1024 * ((numerator : ℝ) / (32 * (denominator : ℝ))) ≤ 49 / 68 := by
  let D := (denominator : ℝ)
  have hD : 0 < D := Nat.cast_pos.mpr hd
  have hc := (Nat.cast_le (α := ℝ)).mpr h
  have hh : (68 : ℝ) * (total : ℝ) * (numerator : ℝ) ≤ 1605632 * D := by
    norm_num only [Nat.cast_mul, Nat.cast_ofNat, show (49 : ℝ) * 32768 = 1605632 by norm_num] at hc
    exact hc
  change (total : ℝ) / 1024 * ((numerator : ℝ) / (32 * D)) ≤ 49 / 68
  rw [show (total : ℝ) / 1024 * ((numerator : ℝ) / (32 * D)) =
      ((total : ℝ) * (numerator : ℝ)) / (32768 * D) by
    field_simp [hD.ne']
    ring]
  apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 32768) hD)).2
  nlinarith only [hh]

set_option maxHeartbeats 800000 in
/-- All sixty-four source binary distance rules have uniform-prior five-bit success at most
49/68, for any normalized response and any POVM. -/
theorem fiveBitBinary_measurement_bound (code : Fin 64) (ψ : Fin 2 → ℂ) (hψ : Normalized ψ)
    (X : Fin 32 → Matrix (Fin 64) (Fin 64) ℂ) (hX : IsMeasurement X) :
    measurementSuccess (fiveBitBinaryQueryMatrix code ψ) X ≤ 49 / 68 := by
  let t := Complex.normSq (ψ 0 - ψ 1) / 2
  let h (j : Fin 6) : ℝ := fiveCertificateWeight code j
  let w (i : Fin 32) : ℝ := h (fiveBitWeight i)
  have hpos (j : Fin 6) : 0 < h j := Nat.cast_pos.mpr (fiveCertificateWeight_pos code j)
  have ht₀ : 0 ≤ t := div_nonneg (Complex.normSq_nonneg _) (by norm_num)
  have ht₁ : t ≤ 1 := by
    have hδ := response_diff_normSq_le_two ψ hψ
    dsimp [t]
    linarith
  have hbound := measurement_bound_of_flat_weights fiveWalsh fiveWalsh_mul_adjoint
    (by decide) fiveWalsh_entry_norm (fiveBitBinaryQueryMatrix code ψ)
    (fiveBinaryGramEigenvalue code t) w (fun i => hpos (fiveBitWeight i))
    (five_binary_query_walsh_gram code ψ hψ t rfl) X hX
  let A := (fiveWeightsTotal code : ℝ) / 1024
  let E₀ := 32 / h 0
  let E₁ := ∑ j : Fin 6, (fiveMultiplicity j : ℝ) *
    (((fiveBitMultiplier code j : ℝ) ^ 2 / 32) / h j)
  have hzero : fiveBitWeight 0 = 0 := (five_weight_zero 0).mpr rfl
  have h_total : (∑ i : Fin 32, w i) = (fiveWeightsTotal code : ℝ) := by
    dsimp only [w]
    rw [sum_fiveBitWeight]
    unfold fiveWeightsTotal
    push_cast
    simp [h, nsmul_eq_mul]
  have hE₀ : A * E₀ ≤ 49 / 68 := by
    have hNat := (Nat.cast_le (α := ℝ)).mpr (five_integer_endpoint_zero code)
    have hh : (68 : ℝ) * (fiveWeightsTotal code : ℝ) ≤ 1568 * h 0 := by
      simpa [h] using hNat
    dsimp only [A, E₀]
    rw [show (fiveWeightsTotal code : ℝ) / 1024 * (32 / h 0) =
        (fiveWeightsTotal code : ℝ) / (32 * h 0) by
      field_simp [(hpos 0).ne']
      norm_num]
    apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 32) (hpos 0))).2
    linarith
  have hE₁ : A * E₁ ≤ 49 / 68 := by
    let D : ℝ := fiveDenominator code
    have hD : 0 < D := Nat.cast_pos.mpr (five_denominator_pos code)
    have hinv (j : Fin 6) : (h j)⁻¹ = (fiveReciprocalNumerator code j : ℝ) / D := by
      have hj : h j * (fiveReciprocalNumerator code j : ℝ) = D := by
        have hhNat := congrArg (fun n : ℕ => (n : ℝ)) (five_denominator_product code j)
        simp only [Nat.cast_mul] at hhNat
        exact hhNat
      apply (eq_div_iff hD.ne').2
      rw [← hj, ← mul_assoc, inv_mul_cancel₀ (hpos j).ne', one_mul]
    have he : E₁ = (fiveWeightedSquareSum code : ℝ) / (32 * D) := by
      dsimp only [E₁]
      unfold fiveWeightedSquareSum
      simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      rw [fiveSpecAbs_cast_sq, div_eq_mul_inv, div_eq_mul_inv, hinv j]
      ring
    rw [he]
    exact five_endpoint_one_of_integer_bound _ _ _ (five_denominator_pos code)
      (five_integer_endpoint_one code)
  have hterm (i : Fin 32) : fiveBinaryGramEigenvalue code t i / w i =
      (1 - t) * (if i = 0 then 32 / w i else 0) +
        t * (((fiveBitMultiplier code (fiveBitWeight i) : ℝ) ^ 2 / 32) / w i) := by
    by_cases hi : i = 0 <;> simp [fiveBinaryGramEigenvalue, hi, add_div] <;> ring
  have hsum : (∑ i : Fin 32, fiveBinaryGramEigenvalue code t i / w i) =
      (1 - t) * E₀ + t * E₁ := by
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    dsimp only [E₀, E₁, w]
    rw [hzero, sum_fiveBitWeight (fun j => ((fiveBitMultiplier code j : ℝ) ^ 2 / 32) / h j)]
    simp only [nsmul_eq_mul]
  have hB : measurementSuccess (fiveBitBinaryQueryMatrix code ψ) X ≤
      A * (∑ i : Fin 32, fiveBinaryGramEigenvalue code t i / w i) := by
    have hSquare : ((32 : ℕ) : ℝ) ^ 2 = 1024 := by norm_num
    simpa only [h_total, A, hSquare] using hbound
  calc
    _ ≤ A * (∑ i : Fin 32, fiveBinaryGramEigenvalue code t i / w i) := hB
    _ = (1 - t) * (A * E₀) + t * (A * E₁) := by rw [hsum]; ring
    _ ≤ (1 - t) * (49 / 68) + t * (49 / 68) :=
      add_le_add (mul_le_mul_of_nonneg_left hE₀ (sub_nonneg.mpr ht₁))
        (mul_le_mul_of_nonneg_left hE₁ ht₀)
    _ = _ := by ring

/-- The original grouped readout is the POVM given by the corresponding rows of the unitary. -/
private theorem unitary_grouped_readout_measurement {M : ℕ}
    (U : Matrix (Fin (M * 2)) (Fin (M * 2)) ℂ) (hU : U ∈ Matrix.unitaryGroup _ _) :
    ∃ X : Fin M → Matrix (Fin (M * 2)) (Fin (M * 2)) ℂ, IsMeasurement X ∧
      ∀ B : Matrix (Fin (M * 2)) (Fin M) ℂ,
        measurementSuccess B X = (1 / (M : ℝ)) * (∑ a : Fin M, ∑ b : Fin 2,
          Complex.normSq ((U * B) (finProdFinEquiv (a, b)) a)) := by
  let row (p q : Fin (M * 2)) := star (U p q)
  let X (a : Fin M) := ∑ b : Fin 2, rankOne (row (finProdFinEquiv (a, b)))
  refine ⟨X, ⟨?_, ?_⟩, ?_⟩
  · intro a
    have hX : (X a).PosSemidef := by
      dsimp only [X]
      rw [Fin.sum_univ_two]
      exact (rankOne_posSemidef _).add (rankOne_posSemidef _)
    refine ⟨hX.isHermitian.eq, fun v => ?_⟩
    rw [← dot_mulVec_eq_sum]
    exact (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hX).2 v)).1
  · ext j k
    have hU' := Matrix.mem_unitaryGroup_iff'.mp hU
    rw [Matrix.star_eq_conjTranspose] at hU'
    have h := congrArg (fun A : Matrix (Fin (M * 2)) (Fin (M * 2)) ℂ => A j k) hU'
    rw [Matrix.mul_apply] at h
    simp only [X, Matrix.sum_apply, rankOne, outer, row, star_star]
    let term (p : Fin (M * 2)) := star (U p j) * U p k
    calc
      _ = ∑ p : Fin M × Fin 2, term (finProdFinEquiv p) :=
        (Fintype.sum_prod_type' (fun a b => term (finProdFinEquiv (a, b)))).symm
      _ = ∑ p, term p := finProdFinEquiv.sum_comp term
      _ = _ := h
  · intro B
    rw [measurementSuccess_eq_sum_dot]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    simp only [X, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro b _
    let p : Fin (M * 2) := finProdFinEquiv (a, b)
    let v (q : Fin (M * 2)) := B q a
    change (star v ⬝ᵥ (rankOne (row p) *ᵥ v)).re = Complex.normSq ((U * B) p a)
    have hd : star (row p) ⬝ᵥ v = (U * B) p a := by
      simp only [dotProduct, Pi.star_apply, row, star_star, Matrix.mul_apply, v]
    have hv : star v ⬝ᵥ row p = star ((U * B) p a) := by
      simp only [dotProduct, Pi.star_apply, row, Matrix.mul_apply, v, star_sum, star_mul]
    rw [rankOne_mulVec_apply, dotProduct_smul, smul_eq_mul, hd, hv, mul_comm,
      Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

/-- The original final-unitary readout of a five-bit binary rule has success at most 49/68,
with the common uniform prior included. -/
theorem fiveBitBinary_projective_bound (code : Fin 64) (ψ : Fin 2 → ℂ) (hψ : Normalized ψ)
    (U : Matrix (Fin 64) (Fin 64) ℂ) (hU : U ∈ Matrix.unitaryGroup _ _) :
    (1 / (32 : ℝ)) * (∑ a : Fin 32, ∑ b : Fin 2,
      Complex.normSq ((U * fiveBitBinaryQueryMatrix code ψ) (finProdFinEquiv (a, b)) a)) ≤
      49 / 68 := by
  obtain ⟨X, hX, hscore⟩ := unitary_grouped_readout_measurement (M := 32) U hU
  have h := fiveBitBinary_measurement_bound code ψ hψ X hX
  rw [hscore] at h
  exact h

/-- The five-bit mask of value six swaps exactly at distances one and two. -/
theorem fiveBit_distanceOneTwo_mask (d : Fin 6) :
    fiveBitResponseMask 6 d = if d = 1 ∨ d = 2 then 1 else 0 := by
  have h : ∀ d : Fin 6, fiveBitResponseMask 6 d = if d = 1 ∨ d = 2 then 1 else 0 := by
    decide
  exact h d

/-- The positive square-root spectrum of the witness, scaled by the square root of 833. -/
private def fiveWitnessRoot (j : Fin 6) : ℕ := ![34, 50, 10, 30, 10, 50] j

/-- Verifies the exact scaled squared spectrum for the witness mask. -/
private theorem fiveWitnessRoot_eq (j : Fin 6) :
    ((if j = 0 then 1056 else 0) + 25 * (fiveBitMultiplier 6 j) ^ 2 : ℤ) =
      (fiveWitnessRoot j : ℤ) ^ 2 := by
  have h : ∀ j : Fin 6, ((if j = 0 then 1056 else 0) + 25 * (fiveBitMultiplier 6 j) ^ 2 : ℤ) =
      (fiveWitnessRoot j : ℤ) ^ 2 := by decide
  exact h j

/-- The witness Gram spectrum is strictly positive in every shell. -/
private theorem fiveWitnessRoot_pos (j : Fin 6) : 0 < fiveWitnessRoot j := by
  have h : ∀ j : Fin 6, 0 < fiveWitnessRoot j := by decide
  exact h j

/-- A pure response with antisymmetric squared norm eight hundred over eight hundred thirty-three. -/
private noncomputable def fiveOptimalResponse : Fin 2 → ℂ :=
  let a := Real.sqrt (33 / 1666 : ℝ)
  let b := Real.sqrt (400 / 833 : ℝ)
  ![((a + b : ℝ) : ℂ), ((a - b : ℝ) : ℂ)]

/-- The proposed five-bit response is normalized. -/
private theorem fiveOptimalResponse_normalized : Normalized fiveOptimalResponse := by
  let a := Real.sqrt (33 / 1666 : ℝ)
  let b := Real.sqrt (400 / 833 : ℝ)
  have ha : a ^ 2 = 33 / 1666 := Real.sq_sqrt (by norm_num)
  have hb : b ^ 2 = 400 / 833 := Real.sq_sqrt (by norm_num)
  unfold Normalized
  rw [Fin.sum_univ_two]
  change ‖((a + b : ℝ) : ℂ)‖ ^ 2 + ‖((a - b : ℝ) : ℂ)‖ ^ 2 = 1
  simp only [Complex.sq_norm, Complex.normSq_ofReal]
  nlinarith [ha, hb]

/-- The proposed response has the required antisymmetric squared norm. -/
private theorem fiveOptimalResponse_parameter :
    (800 / 833 : ℝ) = Complex.normSq (fiveOptimalResponse 0 - fiveOptimalResponse 1) / 2 := by
  let a := Real.sqrt (33 / 1666 : ℝ)
  let b := Real.sqrt (400 / 833 : ℝ)
  have hb : b ^ 2 = 400 / 833 := Real.sq_sqrt (by norm_num)
  change (800 / 833 : ℝ) = Complex.normSq (((a + b : ℝ) : ℂ) - ((a - b : ℝ) : ℂ)) / 2
  rw [← Complex.ofReal_sub, Complex.normSq_ofReal]
  nlinarith [hb]

/-- Builds both an optimal POVM and an optimal final unitary for the source witness. -/
private theorem fiveBit_attainment_witness :
    ∃ (ψ : Fin 2 → ℂ) (X : Fin 32 → Matrix (Fin 64) (Fin 64) ℂ)
      (U : Matrix (Fin 64) (Fin 64) ℂ),
      Normalized ψ ∧ IsMeasurement X ∧
        measurementSuccess (fiveBitBinaryQueryMatrix 6 ψ) X = 49 / 68 ∧
        U ∈ Matrix.unitaryGroup (Fin 64) ℂ ∧
        (1 / (32 : ℝ)) * (∑ a : Fin 32, ∑ b : Fin 2,
          Complex.normSq ((U * fiveBitBinaryQueryMatrix 6 ψ) (finProdFinEquiv (a, b)) a)) =
          49 / 68 := by
  let s := Real.sqrt (1 / 833 : ℝ)
  let σ (i : Fin 32) := s * (fiveWitnessRoot (fiveBitWeight i) : ℝ)
  let d := (49 / 2 : ℝ) * s
  let B := fiveBitBinaryQueryMatrix 6 fiveOptimalResponse
  let S := diagonalInFlatBasis fiveWalsh σ
  let T := diagonalInFlatBasis fiveWalsh (fun i => (σ i)⁻¹)
  have hs : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hsSq : s ^ 2 = 1 / 833 := Real.sq_sqrt (by norm_num)
  have hσ (i : Fin 32) : 0 < σ i :=
    mul_pos hs (Nat.cast_pos.mpr (fiveWitnessRoot_pos (fiveBitWeight i)))
  have hEig (i : Fin 32) :
      fiveBinaryGramEigenvalue 6 (800 / 833) i = (σ i) ^ 2 := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) (fiveWitnessRoot_eq (fiveBitWeight i))
    by_cases hi : i = 0
    · have h₀ := (five_weight_zero i).mpr hi
      simp [h₀] at h
      unfold fiveBinaryGramEigenvalue σ
      rw [ite_eq_left hi, h₀, mul_pow, hsSq]
      linarith
    · have h₀ : fiveBitWeight i ≠ 0 := (five_weight_zero i).not.mpr hi
      simp [h₀] at h
      unfold fiveBinaryGramEigenvalue σ
      rw [ite_eq_right hi, mul_pow, hsSq]
      linarith
  have hG' := five_binary_query_walsh_gram 6 fiveOptimalResponse fiveOptimalResponse_normalized
    (800 / 833) fiveOptimalResponse_parameter
  have hG : Bᴴ * B = diagonalInFlatBasis fiveWalsh (fun i => σ i * σ i) := by
    calc
      _ = (fiveWalsh * fiveWalshᴴ) * (Bᴴ * B) * (fiveWalsh * fiveWalshᴴ) := by
        rw [fiveWalsh_mul_adjoint, Matrix.one_mul, Matrix.mul_one]
      _ = fiveWalsh * ((B * fiveWalsh)ᴴ * (B * fiveWalsh)) * fiveWalshᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by
        change fiveWalsh * ((fiveBitBinaryQueryMatrix 6 fiveOptimalResponse * fiveWalsh)ᴴ *
          (fiveBitBinaryQueryMatrix 6 fiveOptimalResponse * fiveWalsh)) * fiveWalshᴴ = _
        rw [hG']
        simp only [diagonalInFlatBasis, hEig, pow_two]
  have hST : S * T = 1 := by
    dsimp only [S, T]
    rw [diagonalInFlatBasis_mul fiveWalsh_adjoint_mul]
    simp_rw [mul_inv_cancel₀ (hσ _).ne']
    exact diagonalInFlatBasis_one fiveWalsh_mul_adjoint
  have hTS : T * S = 1 := by
    dsimp only [S, T]
    rw [diagonalInFlatBasis_mul fiveWalsh_adjoint_mul]
    simp_rw [inv_mul_cancel₀ (hσ _).ne']
    exact diagonalInFlatBasis_one fiveWalsh_mul_adjoint
  have hsum : (∑ i : Fin 32, σ i) = 784 * s := by
    have hNat : (∑ j : Fin 6, fiveMultiplicity j * fiveWitnessRoot j) = 784 := by decide
    have hReal : ∑ j : Fin 6, (fiveMultiplicity j : ℝ) * (fiveWitnessRoot j : ℝ) = 784 := by
      exact_mod_cast hNat
    unfold σ
    rw [← Finset.mul_sum, sum_fiveBitWeight (fun j => (fiveWitnessRoot j : ℝ))]
    simp only [nsmul_eq_mul, hReal]
    ring
  have hdiag (a : Fin 32) : S a a = (d : ℂ) := by
    dsimp only [S]
    rw [diagonalInFlatBasis_diagonal fiveWalsh_entry_norm, hsum]
    congr 1
    dsimp [d]
    ring
  have hSS : S * S = Bᴴ * B := by
    rw [show S * S = diagonalInFlatBasis fiveWalsh σ * diagonalInFlatBasis fiveWalsh σ from rfl,
      diagonalInFlatBasis_mul fiveWalsh_adjoint_mul, hG]
  have hTherm : T.IsHermitian :=
    (diagonalInFlatBasis_posSemidef fiveWalsh (fun i => inv_nonneg.mpr (hσ i).le)).isHermitian
  obtain ⟨X, hX, hprob, _⟩ := squareRoot_measurement_optimal (by decide) B S T
    (diagonalInFlatBasis_posSemidef fiveWalsh (fun i => (hσ i).le)) hTherm hSS hST hTS d
    (by dsimp [d]; positivity) hdiag
  obtain ⟨U, hU, hReadout⟩ := squareRoot_readout_unitary B S T hTherm hSS hST hTS d hdiag
  refine ⟨fiveOptimalResponse, X, U, fiveOptimalResponse_normalized, hX, ?_, hU, ?_⟩
  · change measurementSuccess B X = _
    rw [hprob]
    simp_rw [hdiag, ← Complex.ofReal_pow, Complex.ofReal_re]
    norm_num [d, mul_pow, hsSq]
  · change (1 / (32 : ℝ)) * (∑ a : Fin 32, ∑ b : Fin 2,
      Complex.normSq ((U * B) (finProdFinEquiv (a, b)) a)) = 49 / 68
    simp_rw [hReadout]
    norm_num [d, mul_pow, hsSq]

/-- The five-bit source oracle that swaps at distances one and two attains 49/68 by a POVM. -/
theorem fiveBit_distanceOneTwo_attains :
    ∃ (ψ : Fin 2 → ℂ) (X : Fin 32 → Matrix (Fin 64) (Fin 64) ℂ),
      Normalized ψ ∧ IsMeasurement X ∧
        measurementSuccess (fiveBitBinaryQueryMatrix 6 ψ) X = 49 / 68 := by
  obtain ⟨ψ, X, _, hψ, hX, hprob, _, _⟩ := fiveBit_attainment_witness
  exact ⟨ψ, X, hψ, hX, hprob⟩

/-- The same strategy attains the exact five-bit optimum using the final unitary measurement
of [MeyerPommersheim2009], Eq. (2.1), with the uniform-prior normalization. -/
theorem fiveBit_distanceOneTwo_projective_attains :
    ∃ (ψ : Fin 2 → ℂ) (U : Matrix (Fin 64) (Fin 64) ℂ),
      Normalized ψ ∧ U ∈ Matrix.unitaryGroup (Fin 64) ℂ ∧
        (1 / (32 : ℝ)) * (∑ a : Fin 32, ∑ b : Fin 2,
          Complex.normSq ((U * fiveBitBinaryQueryMatrix 6 ψ) (finProdFinEquiv (a, b)) a)) =
          49 / 68 := by
  obtain ⟨ψ, _, U, hψ, _, _, hU, hprob⟩ := fiveBit_attainment_witness
  exact ⟨ψ, U, hψ, hU, hprob⟩

end FiveBitBinary

end Qatlib.Papers.HammingDist09.MainResults
