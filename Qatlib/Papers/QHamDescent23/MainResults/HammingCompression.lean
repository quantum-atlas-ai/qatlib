/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QHamDescent23.MainResults.HammingEncoding.HammingStates
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Hamming compression of the mesh Hamiltonian

The product of normalized Hamming states embeds the mesh into the qubit registers.
The encoding preserves the Euclidean norm and intertwines diagonal mesh potentials
and the normalized transverse field. The diagonal result includes coordinate
observables, their products, and the quadratic potential.
See [LengEtAl2023QHD], Propositions 5 and 6 and Corollary 3
([arXiv:2303.01471v1](https://arxiv.org/abs/2303.01471v1)).
-/

@[expose] public section

open scoped Matrix BigOperators
open Matrix Qatlib.Papers.QHamDescent23.MainResults
open Qatlib.Papers.QHamDescent23.MainResults.HammingEncoding

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QHamDescent23

/-- Mesh indices for `d` coordinates with `r + 1` grid points each. -/
abbrev Mesh (d r : ℕ) := Fin d → Fin (r + 1)

/-- Computational basis indices for `d` registers of `r` qubits each. -/
abbrev Registers (d r : ℕ) := Fin d → BitString r

/-- Decode each register by taking its Hamming weight. -/
def decode {d r : ℕ} (b : Registers d r) : Mesh d r :=
  fun i => ⟨weight (b i), Nat.lt_succ_of_le (weight_le (b i))⟩

/-- The columns of the encoding are the products of the normalized Hamming states. -/
def hammingEncoding (d r : ℕ) : Matrix (Registers d r) (Mesh d r) ℂ :=
  fun b j => ∏ i, hammingState r (j i) (b i)

/-- The encoding entry vanishes outside the fiber of its mesh index. -/
private theorem encoding_eq_zero_of_ne {d r : ℕ} {b : Registers d r} {j : Mesh d r}
    (h : decode b ≠ j) : hammingEncoding d r b j = 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, decode b i ≠ j i := by
    by_contra! hn
    exact h (funext hn)
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have hw : weight (b i) ≠ (j i : ℕ) := fun he => hi (Fin.ext he)
  simp [hammingState, hw]

/-- The product Hamming encoding has orthonormal columns. -/
theorem hamming_encoding_adjoint_mul (d r : ℕ) :
    (hammingEncoding d r)ᴴ * hammingEncoding d r = 1 := by
  classical
  ext j k
  simp only [mul_apply, conjTranspose_apply, hammingEncoding, star_prod,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin d) (b : BitString r) =>
    star (hammingState r (j i) b) * hammingState r (k i) b)]
  change (∏ i : Fin d, bracket (hammingState r (j i)) (hammingState r (k i))) = _
  by_cases h : j = k
  · subst k
    have hdiag (i : Fin d) :
        bracket (hammingState r (j i)) (hammingState r (j i)) = 1 := by
      rw [source_lemma5_hamming_orthonormal _ _ _ (Nat.lt_succ_iff.mp (j i).isLt)
        (Nat.lt_succ_iff.mp (j i).isLt), ite_eq_left rfl]
    simp [hdiag]
  · obtain ⟨i, hi⟩ : ∃ i, j i ≠ k i := by
      by_contra! hn
      exact h (funext hn)
    rw [Matrix.one_apply_ne h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [source_lemma5_hamming_orthonormal _ _ _ (Nat.lt_succ_iff.mp (j i).isLt)
      (Nat.lt_succ_iff.mp (k i).isLt), ite_eq_right (fun he => hi (Fin.ext he))]

/-- Encoding a mesh amplitude vector preserves its Euclidean norm. -/
theorem norm_hamming_encoding_mulVec {d r : ℕ} (x : Ket (Mesh d r)) :
    ‖WithLp.toLp 2 (hammingEncoding d r *ᵥ x)‖ = ‖WithLp.toLp 2 x‖ := by
  classical
  have hb : bracket (hammingEncoding d r *ᵥ x) (hammingEncoding d r *ᵥ x) = bracket x x := by
    rw [bracket_eq_dotProduct, bracket_eq_dotProduct, Matrix.star_mulVec,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hamming_encoding_adjoint_mul,
      Matrix.one_mulVec]
  have hre := congrArg Complex.re hb
  have norm_eq {ι : Type} [Fintype ι] (v : Ket ι) :
      ‖WithLp.toLp 2 v‖ ^ 2 = (bracket v v).re := by
    rw [EuclideanSpace.norm_sq_eq, bracket, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    change ‖v i‖ ^ 2 = (star (v i) * v i).re
    rw [Complex.sq_norm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rwa [norm_eq, norm_eq]

/-- The mesh amplitudes in the expansion of the uniform qubit state (F.37). -/
def binomialAmplitudes (d r : ℕ) : Ket (Mesh d r) :=
  fun j => ∏ i, (Real.sqrt ((Nat.choose r (j i) : ℝ) / (2 : ℝ) ^ r) : ℂ)

/-- The product of uniform qubit states is the encoding of the binomial mesh amplitudes. -/
theorem hamming_encoding_binomial (d r : ℕ) :
    hammingEncoding d r *ᵥ binomialAmplitudes d r = fun b => ∏ i, uniformState r (b i) := by
  classical
  funext b
  simp only [mulVec, dotProduct, hammingEncoding, binomialAmplitudes, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin d) (j : Fin (r + 1)) =>
    hammingState r j (b i) * (Real.sqrt ((Nat.choose r j : ℝ) / (2 : ℝ) ^ r) : ℂ))]
  apply Finset.prod_congr rfl
  intro i _
  have hu := congrFun (source_lemma6_uniform_decomposition r) (b i)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hu
  rw [← Fin.sum_univ_eq_sum_range] at hu
  simpa only [mul_comm] using hu.symm

/-- A diagonal operation evaluated on decoded register configurations intertwines with
the corresponding mesh operation. This includes position, products of positions, and
all mesh potentials, independently of their degree. -/
theorem hamming_diagonal_intertwines {d r : ℕ} (f : Mesh d r → ℂ) :
    diagonal (f ∘ decode) * hammingEncoding d r = hammingEncoding d r * diagonal f := by
  classical
  ext b j
  rw [diagonal_mul, mul_diagonal]
  by_cases h : decode b = j
  · simp [Function.comp_apply, h, mul_comm]
  · simp [encoding_eq_zero_of_ne h]

/-- Lift a matrix to one register, with identity action on the other registers. -/
def onRegister {α : Type*} [Fintype α] [DecidableEq α] {d : ℕ}
    (i : Fin d) (A : Matrix α α ℂ) : Matrix (Fin d → α) (Fin d → α) ℂ :=
  fun b c => ∑ a, if c = Function.update b i a then A (b i) a else 0

/-- The normalized mesh ladder matrix, including its endpoints. -/
def meshLadder (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  (↑(Real.sqrt (r : ℝ)) : ℂ)⁻¹ • Matrix.of fun (j k : Fin (r + 1)) =>
    (if (j : ℕ) = (k : ℕ) + 1 then sxCoeffUp r k else 0) +
    (if (j : ℕ) = (k : ℕ) - 1 then sxCoeffDown r k else 0)

/-- The encoded mesh ladder is the normalized qubit transverse field in one register. -/
private theorem ladder_intertwines (r : ℕ) :
    aPrime r * Matrix.of (fun b (k : Fin (r + 1)) => hammingState r (k : ℕ) b) =
    Matrix.of (fun b (k : Fin (r + 1)) => hammingState r (k : ℕ) b) *
      meshLadder r := by
  classical
  ext b k
  have hs := congrFun (source_lemma7_sx_action r k (Nat.lt_succ_iff.mp k.isLt)) b
  rw [← sxMatrix_mulVec] at hs
  simp only [mulVec, dotProduct, sxImage] at hs
  have hu : (∑ j : Fin (r + 1),
      if (j : ℕ) = (k : ℕ) + 1 then hammingState r j b * sxCoeffUp r k else 0) =
      sxCoeffUp r k * hammingState r (↑k + 1) b := by
    by_cases hk : (k : ℕ) + 1 ≤ r
    · let j : Fin (r + 1) := ⟨k.val + 1, Nat.lt_succ_of_le hk⟩
      rw [Finset.sum_eq_single j]
      · simp [j, mul_comm]
      · intro l _ hl
        exact ite_eq_right (fun he => hl (Fin.ext he))
      · simp
    · have hweight : weight b ≠ (k : ℕ) + 1 := by have := weight_le b; omega
      rw [show hammingState r (↑k + 1) b = 0 by simp [hammingState, hweight], mul_zero]
      apply Finset.sum_eq_zero
      intro j _
      exact ite_eq_right (by have := j.isLt; omega)
  have hd : (∑ j : Fin (r + 1),
      if (j : ℕ) = (k : ℕ) - 1 then hammingState r j b * sxCoeffDown r k else 0) =
      sxCoeffDown r k * hammingState r (↑k - 1) b := by
    let j : Fin (r + 1) := ⟨k.val - 1, by have := k.isLt; omega⟩
    rw [Finset.sum_eq_single j]
    · simp [j, mul_comm]
    · intro l _ hl
      exact ite_eq_right (fun he => hl (Fin.ext he))
    · simp
  unfold aPrime meshLadder
  rw [Matrix.smul_mul, Matrix.mul_smul, Complex.ofReal_inv,
    Matrix.smul_apply, Matrix.smul_apply]
  simp only [mul_apply, Matrix.of_apply, hs, mul_add, Finset.sum_add_distrib,
    mul_ite, mul_zero, hu, hd]

/-- Left multiplication by a lifted matrix acts by replacing the selected row coordinate. -/
private theorem onRegister_mul_apply {α β : Type*} [Fintype α] [DecidableEq α] {d : ℕ}
    (i : Fin d) (A : Matrix α α ℂ) (V : Matrix (Fin d → α) β ℂ) (b : Fin d → α) (j : β) :
    (onRegister i A * V) b j = ∑ a, A (b i) a * V (Function.update b i a) j := by
  simp only [mul_apply, onRegister, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq']

/-- Right multiplication by a lifted matrix acts by replacing the selected column coordinate. -/
private theorem mul_onRegister_apply {α β : Type*} [Fintype α] [DecidableEq α] {d : ℕ}
    (i : Fin d) (A : Matrix α α ℂ) (V : Matrix β (Fin d → α) ℂ) (b : β) (j : Fin d → α) :
    (V * onRegister i A) b j = ∑ a, V b (Function.update j i a) * A a (j i) := by
  have hentry (x y : Fin d → α) (M : Matrix α α ℂ) :
      onRegister i M x y = if y = Function.update x i (y i) then M (x i) (y i) else 0 := by
    unfold onRegister
    apply Finset.sum_eq_single (y i)
    · intro a _ ha
      exact ite_eq_right
        (fun h => ha ((Function.update_self i a x).symm.trans (congrFun h i).symm))
    · simp
  have hs (x y : Fin d → α) :
      y = Function.update x i (y i) ↔ x = Function.update y i (x i) := by
    constructor <;> intro h <;> funext k <;> by_cases hk : k = i
    · simp [hk]
    · simpa [Function.update_of_ne hk] using (congrFun h k).symm
    · simp [hk]
    · simpa [Function.update_of_ne hk] using (congrFun h k).symm
  have htrans : (onRegister i A)ᵀ = onRegister i Aᵀ := by
    ext x y
    simp only [transpose_apply, hentry]
    by_cases h : x = Function.update y i (x i)
    · rw [ite_eq_left h, ite_eq_left ((hs y x).mp h)]
    · have h' : ¬ y = Function.update x i (y i) := fun he => h ((hs y x).mpr he)
      rw [ite_eq_right h, ite_eq_right h']
  have he := onRegister_mul_apply i Aᵀ Vᵀ j b
  rw [← htrans, ← transpose_mul] at he
  simpa only [transpose_apply, mul_comm] using he

/-- Applying the normalized transverse field to any qubit register intertwines with the
normalized mesh ladder in that coordinate. Summing over the registers gives the total
transverse kinetic operator. -/
theorem hamming_transverse_intertwines {d r : ℕ} (i : Fin d) :
    onRegister i (aPrime r) * hammingEncoding d r =
      hammingEncoding d r * onRegister i (meshLadder r) := by
  classical
  ext b j
  rw [onRegister_mul_apply, mul_onRegister_apply]
  simp only [hammingEncoding]
  let other := ∏ k ∈ Finset.univ.erase i, hammingState r (j k) (b k)
  have hleft (a : BitString r) :
      (∏ k, hammingState r (j k) (Function.update b i a k)) =
        hammingState r (j i) a * other := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hright (a : Fin (r + 1)) :
      (∏ k, hammingState r (Function.update j i a k) (b k)) =
        hammingState r a (b i) * other := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  simp only [hleft, hright, ← mul_assoc]
  conv_rhs => arg 2; ext a; rw [mul_right_comm]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hm := congrArg (fun M : Matrix (BitString r) (Fin (r + 1)) ℂ => M (b i) (j i))
    (ladder_intertwines r)
  exact congrArg (· * other) (by simpa only [Matrix.mul_apply, Matrix.of_apply] using hm)

end Qatlib.Papers.QHamDescent23
