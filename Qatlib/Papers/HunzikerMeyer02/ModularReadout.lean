/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact readout for a modular Hamming-distance query

[HunzikerMeyer2002], Equation (2), Algorithm B and Theorem 3.
The oracle returns Hamming distance modulo the prescribed response dimension.
We prove the phase identity for that single reply and the readout amplitude
of each candidate after the product of the letter transforms. The matrix
entries below combine the normalization of the input superposition with
that of the letter transform. The response phase is taken as in Algorithm B.
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Papers.HunzikerMeyer02

/-- The response dimension for an alphabet of the given size. -/
def responseModulus (alphabet : ℕ) : ℕ :=
  max 2 (6 - alphabet)

/-- The generator of the response character. -/
noncomputable def responsePhase (modulus : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi / (modulus : ℝ) : ℝ) : ℂ) * Complex.I)

/-- The response modulus is positive for every alphabet size. -/
theorem response_modulus_pos (alphabet : ℕ) : 0 < responseModulus alphabet :=
  lt_of_lt_of_le (by decide : 0 < 2) (le_max_left _ _)

/-- The response character has the required period. -/
theorem response_phase_pow (modulus : ℕ) (hm : 0 < modulus) :
    responsePhase modulus ^ modulus = 1 := by
  have hm' : (modulus : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [responsePhase, ← Complex.exp_nat_mul]
  push_cast
  rw [show (modulus : ℂ) * (2 * (Real.pi : ℂ) / modulus * Complex.I) =
      2 * (Real.pi : ℂ) * Complex.I by field_simp [hm'],
    Complex.exp_two_pi_mul_I]

/-- The response phase has unit modulus, so multiplication by its conjugate cancels it. -/
theorem response_phase_mul_star (modulus : ℕ) :
    responsePhase modulus * star (responsePhase modulus) = 1 := by
  have hnorm : ‖responsePhase modulus‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow]
  norm_num

/-- The sum of a response character and its conjugate is twice its real cosine. -/
theorem response_phase_trace (modulus : ℕ) :
    responsePhase modulus + star (responsePhase modulus) =
      ((2 * Real.cos (2 * Real.pi / (modulus : ℝ)) : ℝ) : ℂ) := by
  unfold responsePhase
  rw [Complex.exp_ofReal_mul_I]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re, mul_zero]
    ring
  · simp only [Complex.add_im, Complex.star_def, Complex.conj_im, Complex.ofReal_im,
      add_neg_cancel]

/-- The response phases for alphabets of size 2, 3 and 4 obey the trace condition in Eq. (2). -/
theorem small_alphabet_phase_trace (alphabet : ℕ)
    (h : alphabet = 2 ∨ alphabet = 3 ∨ alphabet = 4) :
    responsePhase (responseModulus alphabet) + star (responsePhase (responseModulus alphabet)) =
      2 - (alphabet : ℂ) := by
  rw [response_phase_trace]
  rcases h with rfl | rfl | rfl
  · change ((2 * Real.cos (2 * Real.pi / 4) : ℝ) : ℂ) = _
    rw [show 2 * Real.pi / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two]
    norm_num
  · change ((2 * Real.cos (2 * Real.pi / 3) : ℝ) : ℂ) = _
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  · change ((2 * Real.cos (2 * Real.pi / 2) : ℝ) : ℂ) = _
    rw [show 2 * Real.pi / 2 = Real.pi by ring, Real.cos_pi]
    norm_num

/-- The unnormalized letter transform from Eq. (2). -/
def letterEntry {alphabet : ℕ} (phase : ℂ) (row column : Fin alphabet) : ℂ :=
  if row = column then 1 else phase

/-- The inner products of letter rows are zero off the diagonal and alphabet-sized on it. -/
theorem letter_rows_orthogonal {alphabet : ℕ} (phase : ℂ)
    (hunit : phase * star phase = 1) (htrace : phase + star phase = 2 - (alphabet : ℂ))
    (a b : Fin alphabet) :
    (∑ j, letterEntry phase b j * star (letterEntry phase a j)) =
      if b = a then (alphabet : ℂ) else 0 := by
  have hunit' : phase * (starRingEnd ℂ) phase = 1 := hunit
  have htrace' : phase + (starRingEnd ℂ) phase = 2 - (alphabet : ℂ) := htrace
  by_cases h : b = a
  · subst b
    calc
      _ = ∑ _ : Fin alphabet, (1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : a = j <;> simp [letterEntry, hj, hunit']
      _ = _ := by simp
  · have hterm (j : Fin alphabet) :
        letterEntry phase b j * star (letterEntry phase a j) =
          1 + (if a = j then phase - 1 else 0) + (if b = j then star phase - 1 else 0) := by
      by_cases ha : a = j
      · subst j
        simp [letterEntry, h]
      · by_cases hb : b = j
        · simp [letterEntry, ha, hb]
        · simp [letterEntry, ha, hb, hunit']
    simp_rw [hterm]
    simp [Finset.sum_add_distrib, h]
    linear_combination htrace'

/-- The phase of the single modular reply factors into conjugate letter phases. -/
theorem modular_hamming_phase {alphabet length : ℕ} (modulus : ℕ) (hm : 0 < modulus)
    (hidden query : Fin length → Fin alphabet) :
    star (responsePhase modulus) ^ (hammingDist query hidden % modulus) =
      ∏ i, star (letterEntry (responsePhase modulus) (hidden i) (query i)) := by
  have hcycle : star (responsePhase modulus) ^ modulus = 1 := by
    simpa only [star_pow, star_one] using congrArg star (response_phase_pow modulus hm)
  have hmod (distance : ℕ) :
      star (responsePhase modulus) ^ (distance % modulus) =
        star (responsePhase modulus) ^ distance := by
    calc
      _ = star (responsePhase modulus) ^ (distance % modulus) *
            (star (responsePhase modulus) ^ modulus) ^ (distance / modulus) := by
        rw [hcycle, one_pow, mul_one]
      _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [hmod, hammingDist, ← Finset.prod_const, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : hidden i = query i
  · simp [letterEntry, hi]
  · simp [letterEntry, hi, Ne.symm hi]

/-- The candidate amplitude after one modular reply and the letter transforms of Algorithm B. -/
noncomputable def structuredReadout {alphabet length : ℕ}
    (hidden candidate : Fin length → Fin alphabet) : ℂ :=
  let modulus := responseModulus alphabet
  let phase := responsePhase modulus
  ∑ query : Fin length → Fin alphabet,
    (∏ i, letterEntry phase (candidate i) (query i) / (alphabet : ℂ)) *
      star phase ^ (hammingDist query hidden % modulus)

/-- Algorithm B gives amplitude one exactly at the hidden word in bases 2, 3 and 4. -/
theorem structured_readout_exact {alphabet length : ℕ}
    (h : alphabet = 2 ∨ alphabet = 3 ∨ alphabet = 4)
    (hidden candidate : Fin length → Fin alphabet) :
    structuredReadout hidden candidate = if candidate = hidden then 1 else 0 := by
  have halph : (alphabet : ℂ) ≠ 0 := by
    exact_mod_cast (show alphabet ≠ 0 by rcases h with h | h | h <;> omega)
  unfold structuredReadout
  dsimp only
  simp_rw [modular_hamming_phase (responseModulus alphabet) (response_modulus_pos alphabet),
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin length) (j : Fin alphabet) =>
    letterEntry (responsePhase (responseModulus alphabet)) (candidate i) j / (alphabet : ℂ) *
      star (letterEntry (responsePhase (responseModulus alphabet)) (hidden i) j))]
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div,
    letter_rows_orthogonal _ (response_phase_mul_star _) (small_alphabet_phase_trace _ h)]
  simp_rw [ite_div, div_self halph, zero_div]
  rw [Fintype.prod_ite_zero]
  simp [funext_iff]

/-- The single-letter success probability after Grover rotations by `2θ`
starting at marked amplitude `sin θ`. -/
noncomputable def groverLetterSuccess (θ : ℝ) (steps : ℕ) : ℝ :=
  Real.sin ((2 * (steps : ℝ) + 1) * θ) ^ 2

/-- Algorithm C's closest-integer instruction, with half-integer ties rounded up.
The counterexample is strictly away from a tie. -/
noncomputable def printedGroverSteps (θ : ℝ) : ℕ :=
  ⌊Real.pi / (4 * θ) - 1 / 2⌋₊

/-- At alphabet size three, Algorithm C performs zero Grover iterations and
the single-letter success probability is one third. The one-letter instance
satisfies Theorem 4's length condition at `ε = 1/10`. -/
theorem algorithm_c_three_letter_counterexample :
    let θ := Real.arcsin (1 / Real.sqrt 3)
    printedGroverSteps θ = 0 ∧ groverLetterSuccess θ (printedGroverSteps θ) = 1 / 3 ∧
      (1 : ℝ) / 3 < 1 / 2 + 1 / 10 ∧ (1 : ℝ) / 3 < 1 - 1 / 3 ∧
      (1 : ℝ) ≤ -3 * Real.log (1 / 2 + 1 / 10) := by
  dsimp only
  let x := (1 : ℝ) / Real.sqrt 3
  let θ := Real.arcsin x
  have hroot := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)
  have hx : 0 < x := one_div_pos.mpr hroot
  have hxsq : x ^ 2 = (1 : ℝ) / 3 := by
    simp [x, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hl : 1 / 2 < x := by
    apply (sq_lt_sq₀ (by norm_num) hx.le).mp
    rw [hxsq]
    norm_num
  have hu : x ≤ Real.sqrt 2 / 2 := by
    apply (sq_le_sq₀ hx.le (div_nonneg (Real.sqrt_nonneg _) (by norm_num))).mp
    rw [hxsq, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hx1 : x ≤ 1 := by
    apply (sq_le_sq₀ hx.le (by norm_num)).mp
    rw [hxsq]
    norm_num
  have hπ := Real.pi_pos
  have hθlow : Real.pi / 6 < θ := by
    rw [← Real.arcsin_sin (by linarith : -(Real.pi / 2) ≤ Real.pi / 6) (by linarith),
      Real.sin_pi_div_six]
    exact Real.arcsin_lt_arcsin (by norm_num) hl hx1
  have hθhigh : θ ≤ Real.pi / 4 := by
    rw [← Real.arcsin_sin (by linarith : -(Real.pi / 2) ≤ Real.pi / 4) (by linarith),
      Real.sin_pi_div_four]
    exact Real.arcsin_le_arcsin hu
  have hden : 0 < 4 * θ := by linarith
  have hratio : Real.pi / (4 * θ) < 3 / 2 :=
    (div_lt_iff₀ hden).mpr (by linarith)
  have hsteps : printedGroverSteps θ = 0 := by
    apply Nat.lt_one_iff.mp
    apply (Nat.floor_lt' (by decide : (1 : ℕ) ≠ 0)).mpr
    norm_num
    linarith
  change printedGroverSteps θ = 0 ∧ groverLetterSuccess θ (printedGroverSteps θ) = 1 / 3 ∧ _
  rw [hsteps]
  refine ⟨rfl, ?_, by norm_num, by norm_num, ?_⟩
  · simpa [groverLetterSuccess, θ, Real.sin_arcsin (by linarith : -1 ≤ x) hx1] using hxsq
  · have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2 + 1 / 10)
    linarith

/-- The BBHT step count places the final Grover angle within `θ` of the
marked basis vector. The resulting success is at least `1 - sin² θ`. -/
theorem bbht_steps_letter_success (θ : ℝ) (hθ : 0 < θ) (hθmax : θ ≤ Real.pi / 2) :
    1 - Real.sin θ ^ 2 ≤ groverLetterSuccess θ ⌊Real.pi / (4 * θ)⌋₊ := by
  let j := ⌊Real.pi / (4 * θ)⌋₊
  let angle := Real.pi / 2 - (2 * (j : ℝ) + 1) * θ
  have hden : 0 < 4 * θ := mul_pos (by norm_num) hθ
  have hfloor : (j : ℝ) ≤ Real.pi / (4 * θ) := Nat.floor_le (div_nonneg Real.pi_pos.le hden.le)
  have hnext : Real.pi / (4 * θ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlo : -θ ≤ angle := by
    have h := (le_div_iff₀ hden).mp hfloor
    dsimp [angle]
    linarith
  have hhi : angle ≤ θ := by
    have h := (div_lt_iff₀ hden).mp hnext
    dsimp [angle]
    linarith
  have habs : |angle| ≤ θ := abs_le.mpr ⟨hlo, hhi⟩
  have hcos : Real.cos θ ≤ Real.cos angle := by
    rw [← Real.cos_abs angle]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) habs
  have hcospos : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθmax⟩
  have hsq := pow_le_pow_left₀ hcospos hcos 2
  rw [show Real.cos angle = Real.sin ((2 * (j : ℝ) + 1) * θ) by
    dsimp [angle]
    rw [Real.cos_pi_div_two_sub]] at hsq
  unfold groverLetterSuccess
  linarith [Real.sin_sq_add_cos_sq θ]

end Qatlib.Papers.HunzikerMeyer02
