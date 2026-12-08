/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HammingDist09.MainResults.PermutationRank
public import Qatlib.Papers.HunzikerMeyer02.ModularReadout
import Mathlib.Algebra.Star.BigOperators

/-!
# Perfect modulo-four readout for Hamming distance

The additive modulo-four response and the tensor product of the letter transforms in
[HunzikerMeyer2002], Algorithm B and Theorem 3, give a unitary in the original
[MeyerPommersheim2009] model of Eq. (5.3). The response register uses the normalized
four-point Fourier character, and the measured register is the original data register.
-/

@[expose] public section

set_option autoImplicit false

open Matrix
open scoped BigOperators
open Qatlib.Papers.HammingDist09.MainResults (Word dist walshScale natCard_word sum_ite_one_eq_card)
open Qatlib.Foundations.PureStateMath (Normalized TensorGate tensorGate_unitary)

namespace Qatlib.Papers.HammingDist09.MainResults

open Qatlib.Papers.HunzikerMeyer02 (responsePhase responseModulus response_phase_pow
  response_phase_mul_star modular_hamming_phase letterEntry structuredReadout structured_readout_exact)

/-- The standard modulo-four oracle adds the distance to the response register. -/
def hammingModuloFourRule {n : ℕ} (d : Fin (n + 1)) : Equiv.Perm (Fin 4) where
  toFun b := b + Fin.ofNat 4 d.val
  invFun b := b - Fin.ofNat 4 d.val
  left_inv b := add_sub_cancel_right b _
  right_inv b := sub_add_cancel b _

/-- The normalized four-point Fourier response of Hunziker and Meyer's Algorithm B. -/
noncomputable def hammingModuloFourResponse (b : Fin 4) : ℂ :=
  responsePhase 4 ^ b.val / 2

/-- Every coordinate of the chosen Fourier response has squared modulus one quarter. -/
private theorem hamming_modulo_four_response_normalized : Normalized hammingModuloFourResponse := by
  have h : ‖responsePhase 4‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  unfold Normalized
  simp [hammingModuloFourResponse, norm_pow, h, Finset.sum_const,
    Finset.card_univ]
  norm_num

/-- Subtracting a response label multiplies the Fourier coordinate by its conjugate phase. -/
private theorem hamming_four_phase_sub (b c : Fin 4) :
    responsePhase 4 ^ (b - c).val = star (responsePhase 4) ^ c.val * responsePhase 4 ^ b.val := by
  let q := responsePhase 4
  have hq := response_phase_mul_star 4
  change q * star q = 1 at hq
  have hqn : q ≠ 0 := by
    intro h
    rw [h, zero_mul] at hq
    exact zero_ne_one hq
  have hemod : ((b - c).val + c.val) % 4 = b.val := by
    rw [← Fin.val_add, sub_add_cancel]
  have hsum : (b - c).val + c.val = b.val ∨ (b - c).val + c.val = b.val + 4 := by
    omega
  have hper : q ^ 4 = 1 := response_phase_pow 4 (by decide)
  change q ^ (b - c).val = star q ^ c.val * q ^ b.val
  apply mul_left_cancel₀ (pow_ne_zero c.val hqn)
  rw [show q ^ c.val * (star q ^ c.val * q ^ b.val) = q ^ b.val by
    rw [← mul_assoc, ← mul_pow, hq, one_pow, one_mul]]
  rw [← pow_add, add_comm c.val]
  rcases hsum with h | h
  · rw [h]
  · rw [h, pow_add, hper, mul_one]

/-- The actual inverse permutation of Eq. (5.2) yields the prescribed modular phase. -/
private theorem hamming_four_response_phase {n : ℕ} (d : Fin (n + 1)) (b : Fin 4) :
    hammingModuloFourResponse ((hammingModuloFourRule d).symm b) =
      star (responsePhase (responseModulus 2)) ^ (d.val % responseModulus 2) *
        hammingModuloFourResponse b := by
  change responsePhase 4 ^ (b - Fin.ofNat 4 d.val).val / 2 = _
  rw [hamming_four_phase_sub]
  change star (responsePhase 4) ^ (d.val % 4) * responsePhase 4 ^ b.val / 2 =
    star (responsePhase 4) ^ (d.val % 4) * (responsePhase 4 ^ b.val / 2)
  ring

/-- Relabels each ZMod two letter in the Hamming model as the same Hunziker–Meyer letter. -/
def hammingLetterEquiv (n : ℕ) : Word n ≃ (Fin n → Fin 2) :=
  Equiv.piCongrRight fun _ => (ZMod.finEquiv 2).toEquiv.symm

/-- The letter relabeling preserves the original distance. -/
private theorem hamming_four_letter_dist {n : ℕ} (a x : Word n) :
    _root_.hammingDist (hammingLetterEquiv n x) (hammingLetterEquiv n a) = dist a x := by
  unfold _root_.hammingDist Qatlib.Papers.HammingDist09.MainResults.dist
  have hcard := sum_ite_one_eq_card (R := ℕ)
    (fun i : Fin n => hammingLetterEquiv n x i ≠ hammingLetterEquiv n a i)
  change (∑ i : Fin n, if hammingLetterEquiv n x i ≠ hammingLetterEquiv n a i then 1 else 0) =
    (Finset.univ.filter (fun i => hammingLetterEquiv n x i ≠ hammingLetterEquiv n a i)).card at hcard
  rw [← hcard]
  apply Finset.sum_congr rfl
  intro i _
  let e : ZMod 2 ≃ Fin 2 := (ZMod.finEquiv 2).toEquiv.symm
  change (if e (x i) ≠ e (a i) then 1 else 0) = if a i = x i then 0 else 1
  by_cases h : a i = x i <;> simp [h, e.injective.eq_iff, eq_comm]

/-- The product of normalized letter transforms, expressed in the source data coordinates. -/
noncomputable def hammingFourDataReadout (n : ℕ) : Matrix (Word n) (Word n) ℂ :=
  Matrix.of fun y x => walshScale n *
    ∏ i, letterEntry (responsePhase (responseModulus 2))
      (hammingLetterEquiv n y i) (hammingLetterEquiv n x i)

/-- The two factors of the real normalization can be placed inside the product over letters. -/
private theorem hamming_four_normalized_letter_product {n : ℕ} (y x : Word n) :
    walshScale n * walshScale n *
        (∏ i, letterEntry (responsePhase (responseModulus 2))
          (hammingLetterEquiv n y i) (hammingLetterEquiv n x i)) =
      ∏ i, letterEntry (responsePhase (responseModulus 2))
          (hammingLetterEquiv n y i) (hammingLetterEquiv n x i) / (2 : ℂ) := by
  have hscale : walshScale n * walshScale n = ((2 : ℂ) ^ n)⁻¹ := by
    rw [← pow_two, walshScale, inv_pow, ← Complex.ofReal_pow,
      Real.sq_sqrt (by positivity), Complex.ofReal_pow, Complex.ofReal_ofNat]
  rw [hscale, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, div_eq_mul_inv, mul_comm]

/-- A conjugated data-transform entry is the actual oracle phase times the input scale. -/
private theorem hamming_four_conjugate_data_entry {n : ℕ} (a x : Word n) :
    (hammingFourDataReadout n)ᴴ x a = walshScale n *
      star (responsePhase (responseModulus 2)) ^ (dist a x % responseModulus 2) := by
  rw [← hamming_four_letter_dist a x,
    modular_hamming_phase (responseModulus 2) (by decide)]
  simp only [Matrix.conjTranspose_apply, hammingFourDataReadout, Matrix.of_apply,
    star_mul, star_prod]
  have hs : star (walshScale n) = walshScale n := by simp [walshScale]
  rw [hs, mul_comm]

/-- The product readout has exactly the candidate amplitudes calculated by Algorithm B. -/
private theorem hamming_four_readout_product_entry {n : ℕ} (y a : Word n) :
    (hammingFourDataReadout n * (hammingFourDataReadout n)ᴴ) y a =
      structuredReadout (hammingLetterEquiv n a) (hammingLetterEquiv n y) := by
  let e := hammingLetterEquiv n
  rw [Matrix.mul_apply]
  simp_rw [hamming_four_conjugate_data_entry, ← hamming_four_letter_dist a]
  change (∑ x : Word n, (walshScale n *
      (∏ i, letterEntry (responsePhase (responseModulus 2)) (e y i) (e x i))) *
      (walshScale n * star (responsePhase (responseModulus 2)) ^
        (_root_.hammingDist (e x) (e a) % responseModulus 2))) = _
  have ht (x : Word n) : (walshScale n *
        (∏ i, letterEntry (responsePhase (responseModulus 2)) (e y i) (e x i))) *
        (walshScale n * star (responsePhase (responseModulus 2)) ^
          (_root_.hammingDist (e x) (e a) % responseModulus 2)) =
      (∏ i, letterEntry (responsePhase (responseModulus 2)) (e y i) (e x i) / (2 : ℂ)) *
        star (responsePhase (responseModulus 2)) ^
          (_root_.hammingDist (e x) (e a) % responseModulus 2) := by
    rw [← hamming_four_normalized_letter_product y x]
    ring
  simp_rw [ht]
  let f (x : Fin n → Fin 2) :=
    (∏ i, letterEntry (responsePhase (responseModulus 2)) (e y i) (x i) / (2 : ℂ)) *
      star (responsePhase (responseModulus 2)) ^ (_root_.hammingDist x (e a) % responseModulus 2)
  change (∑ x : Word n, f (e x)) = _
  rw [Equiv.sum_comp e f]
  rfl

/-- The product readout is a genuine unitary for the source data register. -/
private theorem hamming_four_data_readout_unitary (n : ℕ) :
    hammingFourDataReadout n ∈ Matrix.unitaryGroup (Word n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext y a
  rw [hamming_four_readout_product_entry, structured_readout_exact (Or.inl rfl), Matrix.one_apply]
  simp [(hammingLetterEquiv n).injective.eq_iff]

/-- At fixed hidden word, the exact queried amplitude is a conjugated readout entry times
the unchanged response character coordinate. -/
private theorem hamming_four_query_entry {n : ℕ} (a x : Word n) (b : Fin 4) :
    permutationQueryMatrix hammingModuloFourRule hammingModuloFourResponse (x, b) a =
      (hammingFourDataReadout n)ᴴ x a * hammingModuloFourResponse b := by
  rw [permutation_query_matrix_entry, hamming_four_response_phase,
    hamming_four_conjugate_data_entry, mul_assoc]

/-- The four-label product-unitary readout implements the cited Algorithm B in the exact
uniform-prior Eq. (5.3) model of [MeyerPommersheim2009], §5. -/
theorem hamming_modulo_four_readout_attains_one (n : ℕ) :
    let U := TensorGate (hammingFourDataReadout n) (1 : Matrix (Fin 4) (Fin 4) ℂ)
    U ∈ Matrix.unitaryGroup _ _ ∧
      permutationReadoutSuccess hammingModuloFourRule hammingModuloFourResponse U = 1 := by
  intro U
  let D := hammingFourDataReadout n
  let B := permutationQueryMatrix (hammingModuloFourRule (n := n)) hammingModuloFourResponse
  have hD := hamming_four_data_readout_unitary n
  have hU : U ∈ Matrix.unitaryGroup _ _ := tensorGate_unitary hD (Submonoid.one_mem _)
  refine ⟨hU, ?_⟩
  have hDD : D * Dᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hD
    rwa [Matrix.star_eq_conjTranspose] at h
  have hMatch (a : Word n) (b : Fin 4) : (U * B) (a, b) a = hammingModuloFourResponse b := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type' (fun x c => U (a,b) (x,c) * B (x,c) a)]
    have hu (x : Word n) (c : Fin 4) : U (a,b) (x,c) = if c = b then D a x else 0 := by
      change TensorGate D (1 : Matrix (Fin 4) (Fin 4) ℂ) (a,b) (x,c) = _
      simp [TensorGate, Matrix.one_apply, mul_ite, eq_comm]
    simp_rw [hu, ite_mul, zero_mul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [B, hamming_four_query_entry, ← mul_assoc, ← Finset.sum_mul]
    rw [← Matrix.mul_apply, hDD, Matrix.one_apply_eq, one_mul]
  unfold permutationReadoutSuccess
  change (1 / (2 : ℝ) ^ n) * (∑ p : Word n × Fin 4, ‖(U * B) p p.1‖ ^ 2) = 1
  rw [Fintype.sum_prod_type' (fun a b => ‖(U * B) (a,b) a‖ ^ 2)]
  have hψ : (∑ b : Fin 4, ‖hammingModuloFourResponse b‖ ^ 2) = 1 :=
    hamming_modulo_four_response_normalized
  simp only [hMatch, hψ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hc : (Fintype.card (Word n) : ℝ) = (2 : ℝ) ^ n := by
    have h := natCard_word n
    rw [Nat.card_eq_fintype_card] at h
    exact_mod_cast h
  rw [hc]
  field_simp [show (2 : ℝ) ^ n ≠ 0 by positivity]

/-- The cited four-label strategy gives `pₙ(r) = 1` for every `r ≥ 4`. -/
theorem hamming_permutation_readout_optimum_of_four_le (n r : ℕ) (hr : 4 ≤ r) :
    permutationReadoutOptimum n r = 1 := by
  have : NeZero r := ⟨by omega⟩
  obtain ⟨hU, h⟩ := hamming_modulo_four_readout_attains_one n
  obtain ⟨τ, φ, V, hφ, hV, hh⟩ :=
    permutation_readout_response_embedding hr hammingModuloFourRule hammingModuloFourResponse
      hamming_modulo_four_response_normalized _ hU
  have hv : (1 : ℝ) ∈ permutationReadoutValues n r := ⟨τ, φ, V, hφ, hV, hh.trans h⟩
  have hb : ∀ p ∈ permutationReadoutValues n r, p ≤ 1 := by
    rintro p ⟨σ, ψ, W, hψ, hW, rfl⟩
    exact permutation_readout_success_le_one σ ψ hψ W hW
  exact le_antisymm (csSup_le ⟨1, hv⟩ hb) (le_csSup ⟨1, hb⟩ hv)

/-- The three-bit example in [MeyerPommersheim2009], §7, improves strictly when the
response dimension increases from three to four. -/
theorem hamming_three_bit_readout_strict_at_four :
    permutationReadoutOptimum 3 3 < permutationReadoutOptimum 3 4 := by
  rw [hamming_permutation_readout_optimum_of_four_le 3 4 le_rfl]
  obtain ⟨σ, ψ, U, hψ, hU, h⟩ := permutation_readout_optimum_attained 3 3
  rw [← h]
  exact (three_bit_ternary_projective_upper σ ψ hψ U hU).trans (by norm_num)

end Qatlib.Papers.HammingDist09.MainResults
