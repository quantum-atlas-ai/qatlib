/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HammingDist09.MainResults.AlgorithmA
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Data.Matrix.Block
import Qatlib.Foundations.Operator.Matrices.MatrixGeometry.State
import Qatlib.Papers.Trainability23.HaarAverages.HaarCompact

/-!
# Rank and readout for Hamming distance permutations

The rank dichotomy in [MeyerPommersheim2009], §6, p. 12 concerns generic responses after
one equal-superposition data query. Each nonzero Walsh response block contributes all
frequencies in its weight shell outside its kernel. The three- and five-bit shell
supports admit finite certificates independent of the response dimension.

The same separation gives the optimal terminal-unitary readout at a fixed response.
For three data bits and three response labels, integer Gram certificates bound
all choices of response permutations. The printed assignment has a witness above
every competing Gram class and attains a global maximum between 0.974 and 0.9745.
For five data bits the corresponding verified interval is (0.9547, 0.9555).
The exact printed five-bit response has optimal success in (0.6365, 0.6366).

Extending the response register preserves any existing strategy, proving the
monotonicity in §7. Algorithm A gives perfect readout in Eq. (5.3) for even
data length and every response dimension at least two. At odd lengths above one,
Theorem 4.2 forces the binary optimum to be strictly below one. A controlled
complement recovers the single-bit exception with certainty.
-/

@[expose] public section

set_option autoImplicit false

open Matrix
open scoped BigOperators ComplexOrder
open Qatlib.Papers.HammingDist09.MainResults
open Qatlib.Foundations.PureStateMath (Normalized Ket normalized_ket)

namespace Qatlib.Papers.HammingDist09.MainResults

/-- The Hamming weight as a label in the finite set of distance shells. -/
def hammingShell {n : ℕ} (x : Word n) : Fin (n + 1) :=
  ⟨wt x, Nat.lt_succ_of_le (wt_le x)⟩

/-- The Walsh character sum of a distance shell, by the weight of the frequency. -/
def hammingKrawtchouk {n : ℕ} (j d : Fin (n + 1)) : ℤ :=
  ∑ i : Fin (n + 1), if i ≤ d then
    (-1 : ℤ) ^ i.val * (Nat.choose j.val i.val : ℤ) *
      (Nat.choose (n - j.val) (d.val - i.val) : ℤ)
    else 0

/-- The source query matrix in [MeyerPommersheim2009], Eq. (5.2). Its column at
`a` is the equal-superposition query for the hidden word `a` and response `ψ`. -/
noncomputable def permutationQueryMatrix {n r : ℕ}
    (σ : Fin (n + 1) → Equiv.Perm (Fin r)) (ψ : Fin r → ℂ) :
    Matrix (Word n × Fin r) (Word n) ℂ :=
  Matrix.of fun xb a => walshScale n * ψ ((σ (hammingShell (a + xb.1))).symm xb.2)

/-- The integer response block at one Walsh weight. A distance contributes the permutation
matrix with an entry at output `b` and input `c` if `σ d c = b`. -/
def permutationShellBlock {n r : ℕ}
    (σ : Fin (n + 1) → Equiv.Perm (Fin r)) (j : Fin (n + 1)) :
    Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun b c => ∑ d, if σ d c = b then hammingKrawtchouk j d else 0

/-- Applies an integer shell block to a complex response. -/
def permutationShellResponse {n r : ℕ}
    (σ : Fin (n + 1) → Equiv.Perm (Fin r)) (ψ : Fin r → ℂ) (j : Fin (n + 1)) :
    Fin r → ℂ :=
  ((permutationShellBlock σ j).map (fun m => (m : ℂ))) *ᵥ ψ

/-- A generic response lies outside the kernels of all the nonzero shell blocks. -/
def IsGenericPermutationResponse {n r : ℕ}
    (σ : Fin (n + 1) → Equiv.Perm (Fin r)) (ψ : Fin r → ℂ) : Prop :=
  ∀ j, permutationShellBlock σ j ≠ 0 → permutationShellResponse σ ψ j ≠ 0

/-- The coefficient of a column depends on the actual Hamming distance in the source oracle. -/
theorem permutation_query_matrix_entry {n r : ℕ} (σ : Fin (n + 1) → Equiv.Perm (Fin r))
    (ψ : Fin r → ℂ) (a x : Word n) (b : Fin r) :
    permutationQueryMatrix σ ψ (x, b) a =
      walshScale n * ψ ((σ ⟨dist a x, Nat.lt_succ_of_le (dist_le a x)⟩).symm b) := by
  change walshScale n * ψ ((σ (hammingShell (a + x))).symm b) = _
  rw [show hammingShell (a + x) = ⟨dist a x, Nat.lt_succ_of_le (dist_le a x)⟩ from
    Fin.ext (dist_eq_wt_add a x).symm]

/-- The unnormalized Walsh character with integer values. -/
private def integerCharacter {n : ℕ} (x w : Word n) : ℤ :=
  (-1 : ℤ) ^ (dot x w).val

/-- The finite transform certificate for the three-bit data register. -/
private theorem three_shell_character_sum (w : Word 3) (d : Fin 4) :
    (∑ x : Word 3, if hammingShell x = d then integerCharacter x w else 0) =
      hammingKrawtchouk (hammingShell w) d := by
  have h : ∀ (w : Word 3) (d : Fin 4),
      (∑ x : Word 3, if hammingShell x = d then integerCharacter x w else 0) =
        hammingKrawtchouk (hammingShell w) d := by decide
  exact h w d

/-- The finite transform certificate for the five-bit data register. -/
private theorem five_shell_character_sum (w : Word 5) (d : Fin 6) :
    (∑ x : Word 5, if hammingShell x = d then integerCharacter x w else 0) =
      hammingKrawtchouk (hammingShell w) d := by
  have h : ∀ (w : Word 5) (d : Fin 6),
      (∑ x : Word 5, if hammingShell x = d then integerCharacter x w else 0) =
        hammingKrawtchouk (hammingShell w) d := by decide
  exact h w d

/-- The block action can be summed directly over the distance rules. -/
private theorem shell_response_sum {n r : ℕ} (σ : Fin (n + 1) → Equiv.Perm (Fin r))
    (ψ : Fin r → ℂ) (j : Fin (n + 1)) (b : Fin r) :
    permutationShellResponse σ ψ j b =
      ∑ d, (hammingKrawtchouk j d : ℂ) * ψ ((σ d).symm b) := by
  simp only [permutationShellResponse, permutationShellBlock, Matrix.mulVec, dotProduct,
    Matrix.map_apply, Matrix.of_apply, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  simp only [Int.cast_ite, Int.cast_zero, ite_mul, zero_mul,
    ← (σ d).eq_symm_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Grouping the Walsh sum by distance gives the corresponding shell response. -/
private theorem fourier_response_sum {n r : ℕ}
    (hTable : ∀ (w : Word n) (d : Fin (n + 1)),
      (∑ x : Word n, if hammingShell x = d then integerCharacter x w else 0) =
        hammingKrawtchouk (hammingShell w) d)
    (σ : Fin (n + 1) → Equiv.Perm (Fin r)) (ψ : Fin r → ℂ) (w : Word n) (b : Fin r) :
    (∑ x : Word n, (integerCharacter x w : ℂ) * ψ ((σ (hammingShell x)).symm b)) =
      permutationShellResponse σ ψ (hammingShell w) b := by
  rw [shell_response_sum]
  calc
    _ = ∑ d : Fin (n + 1), ∑ x : Word n,
        (if hammingShell x = d then (integerCharacter x w : ℂ) else 0) *
          ψ ((σ d).symm b) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      rw [← Finset.sum_mul]
      congr 1
      have hd := congrArg (fun z : ℤ => (z : ℂ)) (hTable w d)
      simpa only [Int.cast_sum, Int.cast_ite, Int.cast_zero] using hd

/-- Walsh transformation of the hidden-word labels separates each query column into the
data character and the response from its weight shell. -/
private theorem permutation_query_walsh_entry {n r : ℕ}
    (hTable : ∀ (w : Word n) (d : Fin (n + 1)),
      (∑ x : Word n, if hammingShell x = d then integerCharacter x w else 0) =
        hammingKrawtchouk (hammingShell w) d)
    (σ : Fin (n + 1) → Equiv.Perm (Fin r)) (ψ : Fin r → ℂ)
    (x w : Word n) (b : Fin r) :
    (permutationQueryMatrix σ ψ * walshGate n) (x, b) w =
      walshGate n x w * (walshScale n * permutationShellResponse σ ψ (hammingShell w) b) := by
  have hxx : x + x = 0 := funext fun i => zmod2_add_self (x i)
  have hshift (z : Word n) :
      walshGate n (z + x) w = walshGate n x w * (integerCharacter z w : ℂ) := by
    simp only [walshGate, Matrix.of_apply, integerCharacter, Int.cast_pow, Int.cast_neg,
      Int.cast_one]
    rw [← neg_one_pow_dot_add]
    ring
  rw [Matrix.mul_apply]
  change (∑ a : Word n,
    walshScale n * ψ ((σ (hammingShell (a + x))).symm b) * walshGate n a w) = _
  calc
    _ = ∑ z : Word n,
        walshScale n * ψ ((σ (hammingShell ((z + x) + x))).symm b) *
          walshGate n (z + x) w := (Equiv.sum_comp (Equiv.addRight x) _).symm
    _ = _ := by
      simp_rw [add_assoc, hxx, add_zero, hshift]
      rw [← fourier_response_sum hTable σ ψ w b]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring

/-- The Gram matrix of columns that factor in an orthonormal data basis is diagonal. -/
private theorem separated_column_gram {A R : Type*} [Fintype A] [DecidableEq A] [Fintype R]
    (W : Matrix A A ℂ) (hW : Wᴴ * W = 1) (v : A → R → ℂ) :
    let B := Matrix.of fun (xb : A × R) a => W xb.1 a * v a xb.2
    Bᴴ * B = Matrix.diagonal (fun a => star (v a) ⬝ᵥ v a) := by
  dsimp only
  ext a c
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  calc
    _ = ∑ x : A, ∑ b : R, star (W x a * v a b) * (W x c * v c b) :=
      Fintype.sum_prod_type' (fun x b => star (W x a * v a b) * (W x c * v c b))
    _ = (∑ x : A, star (W x a) * W x c) * (star (v a) ⬝ᵥ v c) := by
      rw [dotProduct, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      simp only [Pi.star_apply, star_mul]
      ring
    _ = (Wᴴ * W) a c * (star (v a) ⬝ᵥ v c) := by rw [Matrix.mul_apply]; rfl
    _ = _ := by rw [hW]; by_cases h : a = c <;> simp [Matrix.one_apply, h]

/-- Algebraic rank counts exactly the frequencies with a nonzero shell response. -/
private theorem permutation_query_rank_card {n r : ℕ}
    (hTable : ∀ (w : Word n) (d : Fin (n + 1)),
      (∑ x : Word n, if hammingShell x = d then integerCharacter x w else 0) =
        hammingKrawtchouk (hammingShell w) d)
    (σ : Fin (n + 1) → Equiv.Perm (Fin r)) (ψ : Fin r → ℂ) :
    (permutationQueryMatrix σ ψ).rank =
      (Finset.univ.filter fun w : Word n => permutationShellResponse σ ψ (hammingShell w) ≠ 0).card := by
  classical
  let B := permutationQueryMatrix σ ψ
  let W := walshGate n
  let v (w : Word n) (b : Fin r) :=
    walshScale n * permutationShellResponse σ ψ (hammingShell w) b
  have hW : Wᴴ * W = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp (walshGate_unitary n)
    rwa [Matrix.star_eq_conjTranspose] at h
  have hWr : W * Wᴴ = 1 := mul_eq_one_comm.mp hW
  have hRank : B.rank = (B * W).rank := by
    apply le_antisymm _ (Matrix.rank_mul_le_left B W)
    have h := Matrix.rank_mul_le_left (B * W) Wᴴ
    rwa [Matrix.mul_assoc, hWr, Matrix.mul_one] at h
  have hGram : (B * W)ᴴ * (B * W) = Matrix.diagonal (fun w => star (v w) ⬝ᵥ v w) := by
    have h : B * W = Matrix.of (fun (xb : Word n × Fin r) w => W xb.1 w * v w xb.2) := by
      ext xb w
      exact permutation_query_walsh_entry hTable σ ψ xb.1 w xb.2
    rw [h]
    exact separated_column_gram W hW v
  have hScale : walshScale n ≠ 0 := by
    unfold walshScale
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
  have hv (w : Word n) : v w = 0 ↔ permutationShellResponse σ ψ (hammingShell w) = 0 := by
    simp [funext_iff, v, mul_eq_zero, hScale]
  change B.rank = _
  rw [hRank, ← Matrix.rank_conjTranspose_mul_self (B * W), hGram, Matrix.rank_diagonal,
    Fintype.card_subtype]
  congr 1
  ext w
  simp [dotProduct_star_self_eq_zero, hv]


/-- The shells having a nonzero response matrix element. -/
def permutationBlockSupport {n r : ℕ} (σ : Fin (n + 1) → Equiv.Perm (Fin r)) :
    Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun j => permutationShellBlock σ j ≠ 0)

/-- The support of one Boolean distance pattern under the shell transform. -/
private def indicatorSupport {n : ℕ} (flag : Fin (n + 1) → Bool) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun j => (∑ d, if flag d then hammingKrawtchouk j d else 0) ≠ 0)

/-- The support of the full matrix is the union of the supports of each matrix element. -/
private theorem block_support_eq_union {n r : ℕ}
    (σ : Fin (n + 1) → Equiv.Perm (Fin r)) :
    permutationBlockSupport σ = (Finset.univ : Finset (Fin r × Fin r)).biUnion
      (fun bc => indicatorSupport (fun d => decide (σ d bc.2 = bc.1))) := by
  classical
  ext j
  simp only [permutationBlockSupport, indicatorSupport, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_biUnion, decide_eq_true_eq]
  constructor
  · intro hBlock
    by_contra hn
    apply hBlock
    ext a b
    simpa only [permutationShellBlock, Matrix.of_apply, Matrix.zero_apply] using
      not_not.mp (fun hEntry => hn ⟨(a, b), hEntry⟩)
  · rintro ⟨⟨a, b⟩, hEntry⟩ hBlock
    apply hEntry
    simpa only [permutationShellBlock, Matrix.of_apply, Matrix.zero_apply] using
      congrFun (congrFun hBlock a) b

/-- A union of a finite family stays in a collection containing the empty set and closed
under binary union. -/
private theorem biUnion_mem_support_family {A I : Type*} [DecidableEq A] [DecidableEq I]
    (family : Finset (Finset A)) (hEmpty : ∅ ∈ family)
    (hUnion : ∀ a b : ↑family, a.val ∪ b.val ∈ family)
    (s : Finset I) (f : I → Finset A) (h : ∀ i ∈ s, f i ∈ family) :
    s.biUnion f ∈ family := by
  induction s using Finset.induction_on with
  | empty => simpa using hEmpty
  | insert i s _ ih =>
    rw [Finset.biUnion_insert]
    exact hUnion ⟨f i, h i (Finset.mem_insert_self i s)⟩
      ⟨s.biUnion f, ih (fun j hj => h j (Finset.mem_insert_of_mem hj))⟩

/-- A union-closed family containing all three-bit indicator shell supports. -/
private def rankSupportThree : Finset (Finset (Fin 4)) :=
  {∅, {0}, {0, 2}, {0, 3}, {0, 1, 3}, {0, 2, 3}, {0, 1, 2, 3}}

/-- A union-closed family containing all five-bit indicator shell supports. -/
private def rankSupportFive : Finset (Finset (Fin 6)) :=
  {∅, {0}, {0, 2, 4}, {0, 5}, {0, 1, 3, 5}, {0, 2, 4, 5}, {0, 1, 2, 4, 5},
    {0, 1, 3, 4, 5}, {0, 1, 2, 3, 4, 5}}

/-- The sixteen Boolean distance patterns are contained in the certified three-bit family. -/
private theorem indicator_support_three :
    ∀ flag : Fin 4 → Bool, indicatorSupport flag ∈ rankSupportThree := by decide

/-- The sixty-four Boolean distance patterns are contained in the certified five-bit family. -/
private theorem indicator_support_five :
    ∀ flag : Fin 6 → Bool, indicatorSupport flag ∈ rankSupportFive := by decide

/-- Every actual three-bit oracle's block support belongs to the finite certified family. -/
private theorem block_support_three {r : ℕ} (σ : Fin 4 → Equiv.Perm (Fin r)) :
    permutationBlockSupport σ ∈ rankSupportThree := by
  rw [block_support_eq_union]
  exact biUnion_mem_support_family rankSupportThree (by decide) (by decide) _ _
    (fun _ _ => indicator_support_three _)

/-- Every actual five-bit oracle's block support belongs to the finite certified family. -/
private theorem block_support_five {r : ℕ} (σ : Fin 6 → Equiv.Perm (Fin r)) :
    permutationBlockSupport σ ∈ rankSupportFive := by
  rw [block_support_eq_union]
  exact biUnion_mem_support_family rankSupportFive (by decide) (by decide) _ _
    (fun _ _ => indicator_support_five _)

/-- The number of three-bit frequencies in each weight shell. -/
private def multiplicityThree (j : Fin 4) : ℕ := ![1, 3, 3, 1] j

/-- The number of five-bit frequencies in each weight shell. -/
private def multiplicityFive (j : Fin 6) : ℕ := ![1, 5, 10, 10, 5, 1] j

/-- The actual three-bit weight-fiber cardinalities. -/
private theorem three_shell_card :
    ∀ j : Fin 4, (Finset.univ.filter (fun w : Word 3 => hammingShell w = j)).card =
      multiplicityThree j := by decide

/-- The actual five-bit weight-fiber cardinalities. -/
private theorem five_shell_card :
    ∀ j : Fin 6, (Finset.univ.filter (fun w : Word 5 => hammingShell w = j)).card =
      multiplicityFive j := by decide

/-- The weighted size of a support is the number of frequencies in its shells. -/
private theorem support_weighted_card {n : ℕ} (m : Fin (n + 1) → ℕ)
    (hm : ∀ j, (Finset.univ.filter (fun w : Word n => hammingShell w = j)).card = m j)
    (s : Finset (Fin (n + 1))) :
    (Finset.univ.filter (fun w : Word n => hammingShell w ∈ s)).card = ∑ j ∈ s, m j := by
  let all := Finset.univ.filter (fun w : Word n => hammingShell w ∈ s)
  have hMap : Set.MapsTo hammingShell (all : Set (Word n)) (s : Set (Fin (n + 1))) := by
    intro w hw
    exact (Finset.mem_filter.mp hw).2
  change all.card = _
  rw [Finset.card_eq_sum_card_fiberwise hMap]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← hm]
  congr 1
  ext w
  simp only [all, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.right, fun he => ⟨he ▸ hj, he⟩⟩

/-- The generic rank is the number of frequencies whose response block is nonzero. -/
def genericPermutationRank {n r : ℕ} (σ : Fin (n + 1) → Equiv.Perm (Fin r)) : ℕ :=
  (Finset.univ.filter (fun w : Word n => hammingShell w ∈ permutationBlockSupport σ)).card

/-- A nonzero response shell always comes from a nonzero integer response block. -/
private theorem shell_block_ne_zero {n r : ℕ} {σ : Fin (n + 1) → Equiv.Perm (Fin r)}
    {ψ : Fin r → ℂ} {j : Fin (n + 1)} (h : permutationShellResponse σ ψ j ≠ 0) :
    permutationShellBlock σ j ≠ 0 := by
  contrapose! h
  simp [permutationShellResponse, h]

/-- The rank for every response is bounded by the generic rank. -/
private theorem permutation_query_rank_le_generic {n r : ℕ}
    (hTable : ∀ (w : Word n) (d : Fin (n + 1)),
      (∑ x : Word n, if hammingShell x = d then integerCharacter x w else 0) =
        hammingKrawtchouk (hammingShell w) d)
    (σ : Fin (n + 1) → Equiv.Perm (Fin r)) (ψ : Fin r → ℂ) :
    (permutationQueryMatrix σ ψ).rank ≤ genericPermutationRank σ := by
  rw [permutation_query_rank_card hTable, genericPermutationRank]
  apply Finset.card_le_card
  intro w hw
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, permutationBlockSupport] at hw ⊢
  exact shell_block_ne_zero hw

/-- A response avoiding the proper block kernels achieves the generic rank. -/
private theorem permutation_query_rank_eq_generic {n r : ℕ}
    (hTable : ∀ (w : Word n) (d : Fin (n + 1)),
      (∑ x : Word n, if hammingShell x = d then integerCharacter x w else 0) =
        hammingKrawtchouk (hammingShell w) d)
    (σ : Fin (n + 1) → Equiv.Perm (Fin r)) (ψ : Fin r → ℂ)
    (hψ : IsGenericPermutationResponse σ ψ) :
    (permutationQueryMatrix σ ψ).rank = genericPermutationRank σ := by
  rw [permutation_query_rank_card hTable, genericPermutationRank]
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, permutationBlockSupport]
  exact ⟨shell_block_ne_zero, hψ (hammingShell w)⟩

/-- The rank in the three-bit paper model, with a universal upper bound and equality for
every response outside the finitely many proper block kernels. -/
theorem three_bit_permutation_rank {r : ℕ} (σ : Fin 4 → Equiv.Perm (Fin r)) (ψ : Fin r → ℂ) :
    (permutationQueryMatrix σ ψ).rank ≤ genericPermutationRank σ ∧
      (IsGenericPermutationResponse σ ψ →
        (permutationQueryMatrix σ ψ).rank = genericPermutationRank σ) :=
  ⟨permutation_query_rank_le_generic three_shell_character_sum σ ψ,
    permutation_query_rank_eq_generic three_shell_character_sum σ ψ⟩

/-- The rank in the five-bit paper model, with a universal upper bound and equality for
every response outside the finitely many proper block kernels. -/
theorem five_bit_permutation_rank {r : ℕ} (σ : Fin 6 → Equiv.Perm (Fin r)) (ψ : Fin r → ℂ) :
    (permutationQueryMatrix σ ψ).rank ≤ genericPermutationRank σ ∧
      (IsGenericPermutationResponse σ ψ →
        (permutationQueryMatrix σ ψ).rank = genericPermutationRank σ) :=
  ⟨permutation_query_rank_le_generic five_shell_character_sum σ ψ,
    permutation_query_rank_eq_generic five_shell_character_sum σ ψ⟩

/-- The three-bit dichotomy of [MeyerPommersheim2009], §6, p. 12. Either the generic rank
is eight or the query rank of every response is at most five. -/
theorem three_bit_generic_rank_dichotomy {r : ℕ} (σ : Fin 4 → Equiv.Perm (Fin r)) :
    genericPermutationRank σ = 8 ∨
      ∀ ψ : Fin r → ℂ, (permutationQueryMatrix σ ψ).rank ≤ 5 := by
  have h : ∀ s : ↑rankSupportThree,
      (∑ j ∈ s.val, multiplicityThree j) = 8 ∨ (∑ j ∈ s.val, multiplicityThree j) ≤ 5 := by decide
  have hs := h ⟨permutationBlockSupport σ, block_support_three σ⟩
  change (∑ j ∈ permutationBlockSupport σ, multiplicityThree j) = 8 ∨
    (∑ j ∈ permutationBlockSupport σ, multiplicityThree j) ≤ 5 at hs
  rw [← support_weighted_card multiplicityThree three_shell_card] at hs
  change genericPermutationRank σ = 8 ∨ genericPermutationRank σ ≤ 5 at hs
  exact hs.imp_right (fun hr ψ => ((three_bit_permutation_rank σ ψ).1.trans hr))

/-- The five-bit dichotomy of [MeyerPommersheim2009], §6, p. 12. Either the generic rank
is thirty-two or the query rank of every response is at most twenty-two. -/
theorem five_bit_generic_rank_dichotomy {r : ℕ} (σ : Fin 6 → Equiv.Perm (Fin r)) :
    genericPermutationRank σ = 32 ∨
      ∀ ψ : Fin r → ℂ, (permutationQueryMatrix σ ψ).rank ≤ 22 := by
  have h : ∀ s : ↑rankSupportFive,
      (∑ j ∈ s.val, multiplicityFive j) = 32 ∨ (∑ j ∈ s.val, multiplicityFive j) ≤ 22 := by decide
  have hs := h ⟨permutationBlockSupport σ, block_support_five σ⟩
  change (∑ j ∈ permutationBlockSupport σ, multiplicityFive j) = 32 ∨
    (∑ j ∈ permutationBlockSupport σ, multiplicityFive j) ≤ 22 at hs
  rw [← support_weighted_card multiplicityFive five_shell_card] at hs
  change genericPermutationRank σ = 32 ∨ genericPermutationRank σ ≤ 22 at hs
  exact hs.imp_right (fun hr ψ => ((five_bit_permutation_rank σ ψ).1.trans hr))

/-- Every response block that is nonzero gives a proper linear kernel. Generic vectors
avoid the finite union of those kernels. -/
theorem exists_generic_permutation_response {n r : ℕ}
    (σ : Fin (n + 1) → Equiv.Perm (Fin r)) :
    ∃ ψ : Fin r → ℂ, IsGenericPermutationResponse σ ψ := by
  let M (j : Fin (n + 1)) := (permutationShellBlock σ j).map (fun m => (m : ℂ))
  let K (j : ↑(permutationBlockSupport σ)) := LinearMap.ker (M j.val).mulVecLin
  have hK (j : ↑(permutationBlockSupport σ)) : K j ≠ ⊤ := by
    have hj : permutationShellBlock σ j.val ≠ 0 := (Finset.mem_filter.mp j.property).2
    intro he
    have hLin : (M j.val).mulVecLin = 0 := LinearMap.ker_eq_top.mp he
    have hZero : M j.val = 0 := by
      apply Matrix.toLin'.injective
      simpa only [Matrix.toLin'_apply', Matrix.mulVecLin_zero] using hLin
    apply hj
    ext a b
    have hEntry := congrFun (congrFun hZero a) b
    have hInt : ((permutationShellBlock σ j.val a b : ℤ) : ℂ) = 0 := hEntry
    exact_mod_cast hInt
  obtain ⟨ψ, hψ⟩ := Submodule.exists_forall_notMem_of_forall_ne_top K hK
  refine ⟨ψ, fun j hj => ?_⟩
  exact hψ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩

/-- For a nonempty response space the exceptional kernels can be avoided by a normalized
state, as required for the query. -/
theorem exists_normalized_generic_permutation_response {n r : ℕ} [NeZero r]
    (σ : Fin (n + 1) → Equiv.Perm (Fin r)) :
    ∃ ψ : Fin r → ℂ, Normalized ψ ∧ IsGenericPermutationResponse σ ψ := by
  obtain ⟨φ, hφ⟩ := exists_generic_permutation_response σ
  by_cases hzero : φ = 0
  · refine ⟨Ket 0, normalized_ket 0, fun j hj => ?_⟩
    exact (hφ j hj (by simp [permutationShellResponse, hzero])).elim
  · let A : ℝ := ∑ i, ‖φ i‖ ^ 2
    have hA : 0 < A := by
      have hCoord : ∃ i, φ i ≠ 0 := by
        contrapose! hzero
        exact funext hzero
      obtain ⟨i, hi⟩ := hCoord
      exact Finset.sum_pos' (fun j _ => sq_nonneg ‖φ j‖)
        ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.mpr hi) 2⟩
    let q : ℂ := ((Real.sqrt A : ℝ) : ℂ)⁻¹
    have hs : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
    have hq : q ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne')
    refine ⟨q • φ, ?_, fun j hj => ?_⟩
    · have hNorm : ‖q‖ = (Real.sqrt A)⁻¹ := by
        simp only [q, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
      unfold Normalized
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
      change ‖q‖ ^ 2 * A = 1
      rw [hNorm, inv_pow, Real.sq_sqrt hA.le, inv_mul_cancel₀ hA.ne']
    · rw [permutationShellResponse, Matrix.mulVec_smul]
      exact smul_ne_zero hq (hφ j hj)

/-- The ternary distance rules for an exceptional five-bit response. -/
private def exceptionalFiveRule : Fin 6 → Equiv.Perm (Fin 3) :=
  ![Equiv.refl _, Equiv.refl _, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 2,
    (Equiv.swap 0 1).trans (Equiv.swap 1 2)]

/-- Integer ratios of the amplitudes of the exceptional response. -/
private def exceptionalFiveVector : Fin 3 → ℤ := ![0, -1, 1]

/-- The exceptional response kills precisely the weight-one block. -/
private theorem exceptional_five_integer_shell :
    ∀ j : Fin 6, (permutationShellBlock exceptionalFiveRule j *ᵥ exceptionalFiveVector = 0) ↔
      j = 1 := by decide

/-- A normalized response of a generically full-rank five-bit ternary oracle can have
rank twenty-seven. This is an exceptional response in the scope of the §6 dichotomy. -/
theorem five_bit_exceptional_rank_twenty_seven :
    ∃ (σ : Fin 6 → Equiv.Perm (Fin 3)) (ψ : Fin 3 → ℂ), Normalized ψ ∧
      genericPermutationRank σ = 32 ∧ (permutationQueryMatrix σ ψ).rank = 27 := by
  let q : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  let φ : Fin 3 → ℂ := fun i => (exceptionalFiveVector i : ℂ)
  have h₂ : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hq : q ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr h₂.ne')
  refine ⟨exceptionalFiveRule, q • φ, ?_, by decide, ?_⟩
  · have hNorm : ‖q‖ = (Real.sqrt 2)⁻¹ := by
      simp only [q, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h₂]
    unfold Normalized
    rw [Fin.sum_univ_three]
    norm_num [φ, exceptionalFiveVector, norm_mul, hNorm, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · have hShell (j : Fin 6) :
        permutationShellResponse exceptionalFiveRule (q • φ) j = 0 ↔ j = 1 := by
      rw [permutationShellResponse, Matrix.mulVec_smul, smul_eq_zero]
      simp only [hq, false_or]
      have hMap :
          (permutationShellBlock exceptionalFiveRule j).map (fun m => (m : ℂ)) *ᵥ φ =
            fun b => ((permutationShellBlock exceptionalFiveRule j *ᵥ exceptionalFiveVector) b : ℂ) := by
        funext b
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, φ, Int.cast_sum, Int.cast_mul]
      rw [hMap, ← exceptional_five_integer_shell j]
      simp only [funext_iff, Pi.zero_apply, Int.cast_eq_zero]
    rw [permutation_query_rank_card five_shell_character_sum]
    rw [show (Finset.univ.filter fun w : Word 5 =>
        permutationShellResponse exceptionalFiveRule (q • φ) (hammingShell w) ≠ 0) =
        Finset.univ.filter (fun w : Word 5 => hammingShell w ≠ 1) by
      ext w
      simp [hShell]]
    decide


/-- The uniform-prior success of the final unitary and data-label readout in
[MeyerPommersheim2009], Eq. (2.1) and Eq. (5.3). -/
noncomputable def permutationReadoutSuccess {n r : ℕ}
    (σ : Fin (n + 1) → Equiv.Perm (Fin r)) (ψ : Fin r → ℂ)
    (U : Matrix (Word n × Fin r) (Word n × Fin r) ℂ) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ p : Word n × Fin r,
    ‖(U * permutationQueryMatrix σ ψ) p p.1‖ ^ 2

/-- The Euclidean norm of the response in one unscaled Walsh shell. -/
noncomputable def permutationShellMagnitude {n r : ℕ}
    (σ : Fin (n + 1) → Equiv.Perm (Fin r)) (ψ : Fin r → ℂ) (j : Fin (n + 1)) : ℝ :=
  ‖(WithLp.toLp 2 (permutationShellResponse σ ψ j) : EuclideanSpace ℂ (Fin r))‖

/-- The fixed-response optimal readout value, expressed in terms of its Walsh shells. -/
noncomputable def permutationWalshScore {n r : ℕ}
    (σ : Fin (n + 1) → Equiv.Perm (Fin r)) (ψ : Fin r → ℂ) : ℝ :=
  (∑ w : Word n, permutationShellMagnitude σ ψ (hammingShell w)) ^ 2 / ((2 : ℝ) ^ n) ^ 3

/-- The squared amplitude of every Walsh coefficient is the reciprocal of the number of words. -/
private theorem walsh_flat_norm_sq {n : ℕ} (a w : Word n) :
    ‖walshGate n a w‖ ^ 2 = 1 / (2 : ℝ) ^ n := by
  unfold walshGate walshScale
  simp only [Matrix.of_apply, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [inv_pow, Real.sq_sqrt (by positivity), one_div]

/-- The real normalization of the source Walsh matrix. -/
private theorem walsh_scale_norm_sq (n : ℕ) : ‖walshScale n‖ ^ 2 = 1 / (2 : ℝ) ^ n := by
  unfold walshScale
  simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [inv_pow, Real.sq_sqrt (by positivity), one_div]

/-- The corresponding product of a Walsh entry with its conjugate. -/
private theorem walsh_flat_conj_mul {n : ℕ} (a w : Word n) :
    walshGate n a w * star (walshGate n a w) = (((1 / (2 : ℝ) ^ n) : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    walsh_flat_norm_sq]

/-- The square of a column's Euclidean norm is the real diagonal of its column Gram matrix. -/
private theorem col_norm_sq_eq_gram {A I : Type*} [Fintype A] (C : Matrix A I ℂ) (i : I) :
    ‖(WithLp.toLp 2 (fun a => C a i) : EuclideanSpace ℂ A)‖ ^ 2 = ((Cᴴ * C) i i).re := by
  simp only [EuclideanSpace.norm_sq_eq, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
    Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- The Euclidean column mass of a flat-basis readout is bounded by the triangle inequality
after expressing its matched amplitudes as a sum of frequency contributions. -/
private theorem flat_readout_norm_le {A R : Type*} [Fintype A] [Fintype R]
    (D : Matrix (A × R) A ℂ) (W : Matrix A A ℂ) (c : ℝ) (hc : 0 ≤ c)
    (hFlat : ∀ a w, ‖W a w‖ ^ 2 = c) :
    ‖(WithLp.toLp 2 (fun p : A × R => (D * Wᴴ) p p.1) : EuclideanSpace ℂ (A × R))‖ ≤
      Real.sqrt c * ∑ w : A,
        ‖(WithLp.toLp 2 (fun p : A × R => D p w) : EuclideanSpace ℂ (A × R))‖ := by
  let T (w : A) : EuclideanSpace ℂ (A × R) :=
    WithLp.toLp 2 fun p : A × R => D p w * star (W p.1 w)
  have ht (w : A) : ‖T w‖ = Real.sqrt c *
      ‖(WithLp.toLp 2 (fun p : A × R => D p w) : EuclideanSpace ℂ (A × R))‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    simp only [mul_pow, Real.sq_sqrt hc, EuclideanSpace.norm_sq_eq, T,
      norm_mul, norm_star, hFlat, ← Finset.sum_mul]
    rw [mul_comm]
  have hsum :
      (WithLp.toLp 2 (fun p : A × R => (D * Wᴴ) p p.1) : EuclideanSpace ℂ (A × R)) =
        ∑ w, T w := by
    apply WithLp.ofLp_injective
    funext p
    simp only [WithLp.ofLp_sum, Finset.sum_apply, T, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
  rw [hsum, Finset.mul_sum]
  simpa only [ht] using norm_sum_le Finset.univ T

/-- The norm in each frequency is the norm of the physical query's scaled shell response. -/
private theorem permutation_frequency_norm {n r : ℕ}
    (hTable : ∀ (w : Word n) (d : Fin (n + 1)),
      (∑ x : Word n, if hammingShell x = d then integerCharacter x w else 0) =
        hammingKrawtchouk (hammingShell w) d)
    (σ : Fin (n + 1) → Equiv.Perm (Fin r)) (ψ : Fin r → ℂ)
    (U : Matrix (Word n × Fin r) (Word n × Fin r) ℂ) (hU : Uᴴ * U = 1) (w : Word n) :
    ‖(WithLp.toLp 2 (fun p : Word n × Fin r => (U * (permutationQueryMatrix σ ψ * walshGate n)) p w)
        : EuclideanSpace ℂ (Word n × Fin r))‖ =
      ‖walshScale n‖ * permutationShellMagnitude σ ψ (hammingShell w) := by
  let B := permutationQueryMatrix σ ψ * walshGate n
  let v (i : Word n) (b : Fin r) :=
    walshScale n * permutationShellResponse σ ψ (hammingShell i) b
  have hB : B = Matrix.of (fun (p : Word n × Fin r) i => walshGate n p.1 i * v i p.2) := by
    ext p i
    exact permutation_query_walsh_entry hTable σ ψ p.1 i p.2
  have hW : (walshGate n)ᴴ * walshGate n = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp (walshGate_unitary n)
    rwa [Matrix.star_eq_conjTranspose] at h
  have hGram := separated_column_gram (walshGate n) hW v
  dsimp only at hGram
  rw [← hB] at hGram
  have hUD : (U * B)ᴴ * (U * B) = Bᴴ * B := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U B, hU, Matrix.one_mul]
  change ‖(WithLp.toLp 2 (fun p => (U * B) p w) : EuclideanSpace ℂ (Word n × Fin r))‖ = _
  have he : ‖(WithLp.toLp 2 (v w) : EuclideanSpace ℂ (Fin r))‖ =
      ‖walshScale n‖ * permutationShellMagnitude σ ψ (hammingShell w) := by
    change ‖(WithLp.toLp 2 (walshScale n • permutationShellResponse σ ψ (hammingShell w))
      : EuclideanSpace ℂ (Fin r))‖ = _
    rw [WithLp.toLp_smul, norm_smul]
    rfl
  rw [← he]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [col_norm_sq_eq_gram, hUD, hGram, Matrix.diagonal_apply_eq, EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- No final unitary and data-label readout can exceed the fixed-response Walsh value. -/
private theorem permutation_readout_le_walsh_score {n r : ℕ}
    (hTable : ∀ (w : Word n) (d : Fin (n + 1)),
      (∑ x : Word n, if hammingShell x = d then integerCharacter x w else 0) =
        hammingKrawtchouk (hammingShell w) d)
    (σ : Fin (n + 1) → Equiv.Perm (Fin r)) (ψ : Fin r → ℂ)
    (U : Matrix (Word n × Fin r) (Word n × Fin r) ℂ) (hU : U ∈ Matrix.unitaryGroup _ _) :
    permutationReadoutSuccess σ ψ U ≤ permutationWalshScore σ ψ := by
  let N : ℝ := (2 : ℝ) ^ n
  let B := permutationQueryMatrix σ ψ
  let W := walshGate n
  have hN : 0 < N := by dsimp [N]; positivity
  have hU' : Uᴴ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hU
    rwa [Matrix.star_eq_conjTranspose] at h
  have hW : Wᴴ * W = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp (walshGate_unitary n)
    rwa [Matrix.star_eq_conjTranspose] at h
  have hWr : W * Wᴴ = 1 := mul_eq_one_comm.mp hW
  have hD : (U * (B * W)) * Wᴴ = U * B := by
    simp only [Matrix.mul_assoc, hWr, Matrix.mul_one]
  have h := flat_readout_norm_le (U * (B * W)) W (1 / N) (by positivity) walsh_flat_norm_sq
  rw [hD] at h
  have hCol (w : Word n) :
      ‖(WithLp.toLp 2 (fun p : Word n × Fin r => (U * (B * W)) p w)
        : EuclideanSpace ℂ (Word n × Fin r))‖ =
        ‖walshScale n‖ * permutationShellMagnitude σ ψ (hammingShell w) :=
    permutation_frequency_norm hTable σ ψ U hU' w
  simp_rw [hCol, ← Finset.mul_sum] at h
  have hSq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [EuclideanSpace.norm_sq_eq] at hSq
  simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 / N), walsh_scale_norm_sq] at hSq
  change (1 / N) * (∑ p : Word n × Fin r, ‖(U * B) p p.1‖ ^ 2) ≤ _
  change (1 / N) * (∑ p : Word n × Fin r, ‖(U * B) p p.1‖ ^ 2) ≤
    (∑ w : Word n, permutationShellMagnitude σ ψ (hammingShell w)) ^ 2 / N ^ 3
  have hh := mul_le_mul_of_nonneg_left hSq (by positivity : 0 ≤ 1 / N)
  convert hh using 1
  ring

/-- Normalizes a physical response column and supplies a reference ket when the column
vanishes, so even a singular query has a separated orthonormal family. -/
private theorem normalized_frequency_columns {A : Type*} {r : ℕ} [NeZero r]
    (v : A → Fin r → ℂ) :
    ∃ u : A → Fin r → ℂ, (∀ a, Normalized (u a)) ∧ ∀ a,
      (‖(WithLp.toLp 2 (v a) : EuclideanSpace ℂ (Fin r))‖ : ℂ) • u a = v a := by
  classical
  let s (a : A) := ‖(WithLp.toLp 2 (v a) : EuclideanSpace ℂ (Fin r))‖
  let u (a : A) : Fin r → ℂ := if s a = 0 then Ket 0 else ((s a : ℂ)⁻¹) • v a
  have hs (a : A) : Normalized (u a) ∧ (s a : ℂ) • u a = v a := by
    by_cases h : s a = 0
    · have hz : v a = 0 := by
        apply WithLp.toLp_injective 2
        simpa only [s, norm_eq_zero, WithLp.toLp_zero] using h
      simp only [u, ite_eq_left h, normalized_ket, h, Complex.ofReal_zero, zero_smul, true_and, hz]
    · have hp : 0 < s a := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
      have hc : (s a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
      rw [show u a = (s a : ℂ)⁻¹ • v a by simp [u, h]]
      refine ⟨?_, by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]⟩
      have hNorm : ‖(WithLp.toLp 2 ((s a : ℂ)⁻¹ • v a) : EuclideanSpace ℂ (Fin r))‖ = 1 := by
        rw [WithLp.toLp_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hp]
        exact inv_mul_cancel₀ h
      unfold Normalized
      rw [← show ‖(WithLp.toLp 2 ((s a : ℂ)⁻¹ • v a) : EuclideanSpace ℂ (Fin r))‖ ^ 2 =
          ∑ i, ‖((s a : ℂ)⁻¹ • v a) i‖ ^ 2 from EuclideanSpace.norm_sq_eq _,
        hNorm, one_pow]
  exact ⟨u, fun a => (hs a).1, fun a => (hs a).2⟩

/-- The source final unitary attains the fixed-response Walsh value. -/
private theorem permutation_readout_attains_walsh_score {n r : ℕ} [NeZero r]
    (hTable : ∀ (w : Word n) (d : Fin (n + 1)),
      (∑ x : Word n, if hammingShell x = d then integerCharacter x w else 0) =
        hammingKrawtchouk (hammingShell w) d)
    (σ : Fin (n + 1) → Equiv.Perm (Fin r)) (ψ : Fin r → ℂ) :
    ∃ U : Matrix (Word n × Fin r) (Word n × Fin r) ℂ, U ∈ Matrix.unitaryGroup _ _ ∧
      permutationReadoutSuccess σ ψ U = permutationWalshScore σ ψ := by
  let N : ℝ := (2 : ℝ) ^ n
  let B := permutationQueryMatrix σ ψ
  let W := walshGate n
  let v (i : Word n) (b : Fin r) :=
    walshScale n * permutationShellResponse σ ψ (hammingShell i) b
  let s (i : Word n) := ‖(WithLp.toLp 2 (v i) : EuclideanSpace ℂ (Fin r))‖
  obtain ⟨u, hu, hsu⟩ := normalized_frequency_columns v
  let V := Matrix.of fun (p : Word n × Fin r) i => W p.1 i * u i p.2
  let S := W * Matrix.diagonal (fun i => (s i : ℂ)) * Wᴴ
  let Z := V * Wᴴ
  have hN : 0 < N := by dsimp [N]; positivity
  have hW : Wᴴ * W = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp (walshGate_unitary n)
    rwa [Matrix.star_eq_conjTranspose] at h
  have hWr : W * Wᴴ = 1 := mul_eq_one_comm.mp hW
  have hV : Vᴴ * V = 1 := by
    rw [show Vᴴ * V = Matrix.diagonal (fun i => star (u i) ⬝ᵥ u i) from
      separated_column_gram W hW u, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact (Qatlib.Foundations.PureStateMath.normalized_iff_inner_self (u i)).mp (hu i)
  have hZ : Zᴴ * Z = 1 := by
    simp only [Z, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V Wᴴ, hV, Matrix.one_mul, hWr]
  have hB₁ : B * W = V * Matrix.diagonal (fun i => (s i : ℂ)) := by
    ext p i
    rw [show (B * W) p i = _ from permutation_query_walsh_entry hTable σ ψ p.1 i p.2,
      Matrix.mul_diagonal]
    have hh := congrFun (hsu i) p.2
    change (s i : ℂ) * u i p.2 = v i p.2 at hh
    change W p.1 i * v i p.2 = (W p.1 i * u i p.2) * (s i : ℂ)
    rw [← hh]
    ring
  have hZS : Z * S = B := by
    calc
      _ = V * (Wᴴ * W) * Matrix.diagonal (fun i => (s i : ℂ)) * Wᴴ := by
        simp only [Z, S, Matrix.mul_assoc]
      _ = _ := by rw [hW, Matrix.mul_one, ← hB₁, Matrix.mul_assoc, hWr, Matrix.mul_one]
  let e := (Fintype.equivFin (Word n)).symm
  let Z' := Z.submatrix id e
  have hZ' : Z'ᴴ * Z' = 1 := by
    ext i j
    have hh := congrArg (fun A : Matrix (Word n) (Word n) ℂ => A (e i) (e j)) hZ
    simpa only [Z', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      id_eq, Matrix.one_apply, e.injective.eq_iff] using hh
  let emb (i : Fin (Fintype.card (Word n))) : Word n × Fin r := (e i, 0)
  have hEmb : Function.Injective emb := fun _ _ h => e.injective (congrArg Prod.fst h)
  obtain ⟨Q, hQ, hQr, hcols⟩ :=
    Qatlib.Foundations.MatrixGeometry.State.exists_unitary_extend_cols Z' emb hEmb hZ'
  have hQunit : Qᴴ ∈ Matrix.unitaryGroup (Word n × Fin r) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact hQr
  refine ⟨Qᴴ, hQunit, ?_⟩
  have hQZ (p : Word n × Fin r) (a : Word n) : (Qᴴ * Z) p a = if p = (a, 0) then 1 else 0 := by
    have hcol (q : Word n × Fin r) : Q q (a, 0) = Z q a := by
      have hh := hcols q (e.symm a)
      simpa only [emb, e.apply_symm_apply, Z', Matrix.submatrix_apply, id_eq] using hh
    have hh := congrArg (fun M : Matrix (Word n × Fin r) (Word n × Fin r) ℂ => M p (a, 0)) hQ
    simpa only [Matrix.mul_apply, Matrix.one_apply, hcol] using hh
  have hVal (a : Word n) (b : Fin r) :
      (Qᴴ * B) (a, b) a = if b = 0 then S a a else 0 := by
    rw [← hZS, ← Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [hQZ, Prod.mk.injEq, ite_mul, one_mul, zero_mul]
    by_cases hb : b = 0
    · simp [hb, Finset.sum_ite_eq]
    · simp [hb]
  have hDiag (a : Word n) : S a a = (((∑ i, s i) / N : ℝ) : ℂ) := by
    rw [show S a a = ∑ i, W a i * (s i : ℂ) * star (W a i) by
      rw [show S = W * Matrix.diagonal (fun i => (s i : ℂ)) * Wᴴ from rfl, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]]
    have hTerm (i : Word n) :
        W a i * (s i : ℂ) * star (W a i) = ((s i / N : ℝ) : ℂ) := by
      calc
        _ = (s i : ℂ) * (W a i * star (W a i)) := by ring
        _ = _ := by
          rw [show W a i * star (W a i) = ((1 / N : ℝ) : ℂ) from walsh_flat_conj_mul a i,
            ← Complex.ofReal_mul]
          congr 1
          ring
    simp_rw [hTerm, ← Complex.ofReal_sum, ← Finset.sum_div]
  have hCard : (Fintype.card (Word n) : ℝ) = N := by
    have h := natCard_word n
    rw [Nat.card_eq_fintype_card] at h
    change (Fintype.card (Word n) : ℝ) = (2 : ℝ) ^ n
    exact_mod_cast h
  have hs (i : Word n) : s i = ‖walshScale n‖ * permutationShellMagnitude σ ψ (hammingShell i) := by
    change ‖(WithLp.toLp 2 (walshScale n • permutationShellResponse σ ψ (hammingShell i))
      : EuclideanSpace ℂ (Fin r))‖ = _
    rw [WithLp.toLp_smul, norm_smul]
    rfl
  have hSum : (∑ i : Word n, s i) =
      ‖walshScale n‖ * ∑ i : Word n, permutationShellMagnitude σ ψ (hammingShell i) := by
    simp_rw [hs, Finset.mul_sum]
  unfold permutationReadoutSuccess permutationWalshScore
  change (1 / N) * ∑ p : Word n × Fin r, ‖(Qᴴ * B) p p.1‖ ^ 2 = _
  rw [Fintype.sum_prod_type' (fun a b => ‖(Qᴴ * B) (a, b) a‖ ^ 2)]
  simp_rw [hVal, hDiag]
  have hResp :
      (∑ b : Fin r, ‖if b = 0 then (((∑ i, s i) / N : ℝ) : ℂ) else 0‖ ^ 2) =
        ((∑ i, s i) / N) ^ 2 := by
    rw [Finset.sum_eq_single (0 : Fin r)]
    · rw [ite_eq_left rfl, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    · intro b _ hb
      simp [hb]
    · simp
  simp only [hResp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCard]
  change _ = (∑ w : Word n, permutationShellMagnitude σ ψ (hammingShell w)) ^ 2 / N ^ 3
  have hScaleSq : ‖walshScale n‖ ^ 2 = 1 / N := walsh_scale_norm_sq n
  rw [hSum, div_pow, mul_pow, hScaleSq]
  field_simp [hN.ne']

/-- Exact terminal-unitary optimum for a fixed three-bit response rule and state, including
queries with missing Walsh shells. The state normalization is needed only for probability
interpretation and the later optimization over all states. -/
theorem three_bit_permutation_readout_optimal {r : ℕ} [NeZero r]
    (σ : Fin 4 → Equiv.Perm (Fin r)) (ψ : Fin r → ℂ) :
    (∀ U : Matrix (Word 3 × Fin r) (Word 3 × Fin r) ℂ, U ∈ Matrix.unitaryGroup _ _ →
      permutationReadoutSuccess σ ψ U ≤ permutationWalshScore σ ψ) ∧
    (∃ U : Matrix (Word 3 × Fin r) (Word 3 × Fin r) ℂ, U ∈ Matrix.unitaryGroup _ _ ∧
      permutationReadoutSuccess σ ψ U = permutationWalshScore σ ψ) :=
  ⟨permutation_readout_le_walsh_score three_shell_character_sum σ ψ,
    permutation_readout_attains_walsh_score three_shell_character_sum σ ψ⟩

/-- Exact terminal-unitary optimum for a fixed five-bit response rule and state, including
queries with missing Walsh shells. -/
theorem five_bit_permutation_readout_optimal {r : ℕ} [NeZero r]
    (σ : Fin 6 → Equiv.Perm (Fin r)) (ψ : Fin r → ℂ) :
    (∀ U : Matrix (Word 5 × Fin r) (Word 5 × Fin r) ℂ, U ∈ Matrix.unitaryGroup _ _ →
      permutationReadoutSuccess σ ψ U ≤ permutationWalshScore σ ψ) ∧
    (∃ U : Matrix (Word 5 × Fin r) (Word 5 × Fin r) ℂ, U ∈ Matrix.unitaryGroup _ _ ∧
      permutationReadoutSuccess σ ψ U = permutationWalshScore σ ψ) :=
  ⟨permutation_readout_le_walsh_score five_shell_character_sum σ ψ,
    permutation_readout_attains_walsh_score five_shell_character_sum σ ψ⟩


/-- The six permutations of the three response labels, in lexicographic order. -/
private def ternaryPermutation (code : Fin 6) : Equiv.Perm (Fin 3) :=
  ![Equiv.refl _, Equiv.swap 1 2, Equiv.swap 0 1,
    (Equiv.swap 1 2).trans (Equiv.swap 0 1),
    (Equiv.swap 0 1).trans (Equiv.swap 1 2), Equiv.swap 0 2] code

/-- Every ternary response permutation is represented. -/
private theorem ternary_permutation_surjective : Function.Surjective ternaryPermutation := by
  change ∀ p : Equiv.Perm (Fin 3), ∃ i : Fin 6, ternaryPermutation i = p
  decide

/-- A normalized ternary rule has identity at distance zero and arbitrary remaining permutations. -/
private def ternaryCodedRule (code : Fin 6 × Fin 6 × Fin 6) : Fin 4 → Equiv.Perm (Fin 3) :=
  ![Equiv.refl _, ternaryPermutation code.1, ternaryPermutation code.2.1,
    ternaryPermutation code.2.2]

/-- The source ternary assignment in [MeyerPommersheim2009], §6, p. 11. At distances
zero through three the permutations are the identity, (12), (132), and (123). -/
def threeBitPrintedTernaryRule : Fin 4 → Equiv.Perm (Fin 3) :=
  ![Equiv.refl _, Equiv.swap 0 1, (Equiv.swap 0 1).trans (Equiv.swap 1 2),
    (Equiv.swap 1 2).trans (Equiv.swap 0 1)]

/-- The integer Gram matrix of the linear response within one ternary Walsh shell. -/
private def ternaryShellGram {n : ℕ} (σ : Fin (n + 1) → Equiv.Perm (Fin 3)) (j : Fin (n + 1)) :
    Matrix (Fin 3) (Fin 3) ℤ :=
  (permutationShellBlock σ j)ᵀ * permutationShellBlock σ j

/-- Relabels only the oracle output so that the distance-zero permutation is the identity. -/
private def normalizeTernaryRule {n : ℕ} (σ : Fin (n + 1) → Equiv.Perm (Fin 3)) (d : Fin (n + 1)) :
    Equiv.Perm (Fin 3) :=
  (σ d).trans (σ 0).symm

/-- Every normalized ternary rule has a distance code. -/
private theorem normalized_ternary_rule_coded (σ : Fin 4 → Equiv.Perm (Fin 3)) :
    ∃ code, normalizeTernaryRule σ = ternaryCodedRule code := by
  obtain ⟨a, ha⟩ := ternary_permutation_surjective (normalizeTernaryRule σ 1)
  obtain ⟨b, hb⟩ := ternary_permutation_surjective (normalizeTernaryRule σ 2)
  obtain ⟨c, hc⟩ := ternary_permutation_surjective (normalizeTernaryRule σ 3)
  refine ⟨(a, b, c), ?_⟩
  funext d
  fin_cases d
  · ext i
    simp [normalizeTernaryRule, ternaryCodedRule]
  · exact ha.symm
  · exact hb.symm
  · exact hc.symm

/-- Reindexing all response outputs by a common permutation preserves the shell Gram matrices. -/
private theorem normalize_ternary_rule_gram {n : ℕ} (σ : Fin (n + 1) → Equiv.Perm (Fin 3))
    (j : Fin (n + 1)) :
    ternaryShellGram (normalizeTernaryRule σ) j = ternaryShellGram σ j := by
  have hBlock (x y : Fin 3) : permutationShellBlock (normalizeTernaryRule σ) j x y =
      permutationShellBlock σ j (σ 0 x) y := by
    simp only [permutationShellBlock, Matrix.of_apply, normalizeTernaryRule, Equiv.trans_apply,
      Equiv.symm_apply_eq]
  ext a b
  simp only [ternaryShellGram, Matrix.mul_apply, Matrix.transpose_apply, hBlock]
  exact Equiv.sum_comp (σ 0) (fun i =>
    permutationShellBlock σ j i a * permutationShellBlock σ j i b)

/-- Distance codes and positive integer tangent weights for the thirty-three Gram signatures. -/
private def ternaryCertificates : Array ((Fin 6 × Fin 6 × Fin 6) × (Fin 4 → ℕ)) := #[
  ((2, 4, 3), ![38396, 28058, 23624, 29830]),
  ((0, 0, 0), ![80000, 1, 1, 1]),
  ((0, 0, 1), ![73937, 11547, 11547, 11547]),
  ((0, 0, 3), ![70711, 14142, 14142, 14142]),
  ((0, 1, 0), ![31623, 18974, 18974, 56921]),
  ((0, 1, 1), ![65320, 23094, 1, 23094]),
  ((0, 1, 2), ![31413, 27738, 16741, 47585]),
  ((0, 1, 3), ![39494, 28308, 15991, 40855]),
  ((0, 3, 0), ![58310, 14142, 14142, 42426]),
  ((0, 3, 1), ![28576, 28492, 17824, 46851]),
  ((0, 3, 3), ![56569, 28284, 1, 28284]),
  ((0, 3, 4), ![29842, 29494, 17029, 45053]),
  ((1, 0, 1), ![65320, 1, 1, 46188]),
  ((1, 0, 2), ![60553, 14142, 14142, 39158]),
  ((1, 0, 3), ![49626, 19937, 19937, 39401]),
  ((1, 1, 0), ![69282, 1, 23094, 1]),
  ((1, 1, 2), ![65320, 11547, 23094, 11547]),
  ((1, 1, 3), ![50000, 17321, 30000, 17321]),
  ((1, 2, 0), ![29481, 16537, 27381, 49612]),
  ((1, 2, 1), ![34485, 19999, 19999, 53018]),
  ((1, 2, 3), ![52915, 20000, 11547, 44721]),
  ((1, 2, 4), ![29140, 32760, 18914, 35470]),
  ((1, 2, 5), ![28928, 24760, 25022, 42960]),
  ((1, 3, 0), ![31876, 16811, 25773, 50432]),
  ((1, 3, 2), ![38673, 24342, 23484, 38370]),
  ((1, 3, 5), ![40025, 24050, 23897, 36737]),
  ((3, 0, 3), ![56569, 1, 1, 56569]),
  ((3, 0, 4), ![50990, 14142, 14142, 50990]),
  ((3, 1, 2), ![32829, 19346, 33508, 28831]),
  ((3, 1, 5), ![55377, 11547, 20000, 41633]),
  ((3, 3, 0), ![63246, 1, 28284, 1]),
  ((3, 3, 4), ![61644, 14142, 24495, 14142]),
  ((3, 4, 0), ![46904, 14142, 24495, 42426])
]

/-- For each normalized rule, the representative and input permutation of its Gram signature. -/
private def ternaryGramIndex : Fin 6 → Array (Fin 33 × Fin 6 × Bool) := ![
  #[
    (1, 0, false), (2, 0, false), (2, 3, false), (3, 0, false), (3, 1, false), (2, 2, false),
    (4, 0, false), (5, 0, false), (6, 0, false), (7, 0, false), (7, 1, false), (6, 1, false),
    (4, 3, false), (6, 5, false), (5, 3, false), (7, 3, false), (7, 5, false), (6, 3, false),
    (8, 0, false), (9, 0, false), (9, 3, false), (10, 0, false), (11, 0, false), (9, 4, false),
    (8, 1, false), (9, 1, false), (9, 5, false), (11, 1, false), (10, 0, true), (9, 2, false),
    (4, 2, false), (6, 4, false), (6, 2, false), (7, 4, false), (7, 2, false), (5, 2, false)
  ],
  #[
    (4, 0, true), (12, 0, false), (13, 0, false), (14, 0, false), (14, 1, false), (13, 1, false),
    (15, 0, false), (2, 0, true), (16, 0, false), (17, 0, false), (17, 1, false), (16, 1, false),
    (18, 0, false), (19, 0, false), (9, 3, true), (20, 0, false), (21, 0, false), (22, 0, false),
    (23, 0, false), (13, 4, true), (24, 0, false), (7, 2, true), (0, 5, false), (25, 0, false),
    (23, 1, false), (13, 5, true), (25, 1, false), (0, 4, false), (7, 3, true), (24, 1, false),
    (18, 1, false), (19, 1, false), (22, 1, false), (21, 1, false), (20, 0, true), (9, 2, true)
  ],
  #[
    (4, 3, true), (13, 5, false), (12, 3, false), (14, 3, false), (14, 5, false), (13, 3, false),
    (18, 0, true), (9, 1, true), (19, 5, false), (21, 4, true), (20, 3, true), (22, 5, false),
    (15, 3, false), (16, 5, false), (2, 3, true), (17, 1, true), (17, 4, true), (16, 3, false),
    (23, 3, false), (25, 2, true), (13, 0, true), (7, 1, true), (0, 2, false), (24, 3, false),
    (23, 5, false), (24, 5, false), (13, 2, true), (0, 0, false), (7, 4, true), (25, 0, true),
    (18, 2, true), (22, 3, false), (19, 3, false), (20, 3, false), (21, 1, true), (9, 4, true)
  ],
  #[
    (8, 0, true), (19, 1, true), (19, 5, true), (26, 0, false), (27, 0, false), (19, 2, true),
    (23, 0, true), (6, 4, true), (28, 0, false), (14, 2, true), (0, 0, true), (29, 0, false),
    (23, 3, true), (29, 2, true), (6, 0, true), (14, 1, true), (0, 3, true), (28, 3, false),
    (30, 0, false), (16, 4, true), (16, 0, true), (3, 1, true), (31, 0, false), (16, 3, true),
    (32, 0, false), (22, 3, true), (22, 4, true), (27, 0, true), (11, 1, true), (22, 0, true),
    (23, 4, true), (28, 4, false), (29, 1, true), (14, 5, true), (0, 4, true), (6, 3, true)
  ],
  #[
    (8, 1, true), (19, 0, true), (19, 3, true), (27, 1, false), (26, 0, true), (19, 4, true),
    (23, 1, true), (6, 5, true), (29, 1, false), (0, 1, true), (14, 3, true), (28, 1, false),
    (23, 5, true), (28, 5, false), (6, 2, true), (0, 5, true), (14, 4, true), (29, 0, true),
    (32, 0, true), (22, 2, true), (22, 1, true), (11, 0, true), (27, 1, true), (22, 5, true),
    (30, 1, false), (16, 5, true), (16, 2, true), (31, 0, true), (3, 0, true), (16, 1, true),
    (23, 2, true), (29, 2, false), (28, 2, false), (0, 2, true), (14, 0, true), (6, 1, true)
  ],
  #[
    (4, 2, true), (13, 4, false), (13, 2, false), (14, 4, false), (14, 2, false), (12, 2, false),
    (18, 1, true), (9, 0, true), (22, 4, false), (20, 2, true), (21, 4, false), (19, 4, false),
    (18, 2, false), (22, 2, false), (9, 5, true), (21, 0, true), (20, 2, false), (19, 2, false),
    (23, 4, false), (24, 4, false), (25, 1, true), (7, 5, true), (0, 1, false), (13, 3, true),
    (23, 2, false), (25, 2, false), (24, 2, false), (0, 3, false), (7, 0, true), (13, 1, true),
    (15, 2, false), (16, 4, false), (16, 2, false), (17, 4, false), (17, 0, true), (2, 2, true)
  ]
]

/-- The index of the last two permutation codes within a certificate row. -/
private def ternaryCodeOrdinal (code : Fin 6 × Fin 6 × Fin 6) : ℕ :=
  code.2.1.val * 6 + code.2.2.val

/-- The certified Gram representative of the normalized code. -/
private def ternaryRepresentative (code : Fin 6 × Fin 6 × Fin 6) : Fin 33 :=
  ((ternaryGramIndex code.1)[ternaryCodeOrdinal code]!).1

/-- The input-coordinate permutation relating the code to its representative. -/
private def ternaryBasisChange (code : Fin 6 × Fin 6 × Fin 6) : Equiv.Perm (Fin 3) :=
  ternaryPermutation ((ternaryGramIndex code.1)[ternaryCodeOrdinal code]!).2.1

/-- The query rule of one certified Gram representative. -/
private def ternaryRepresentativeRule (i : Fin 33) : Fin 4 → Equiv.Perm (Fin 3) :=
  ternaryCodedRule (ternaryCertificates[i.val]!).1

/-- Integer weights scaled by ten thousand, all positive including on vanishing blocks. -/
private def ternaryWeight (i : Fin 33) : Fin 4 → ℕ :=
  (ternaryCertificates[i.val]!).2

/-- The source assignment is the first certified representative. -/
private theorem ternary_representative_zero :
    ternaryRepresentativeRule 0 = threeBitPrintedTernaryRule := by decide

/-- Conjugates all permutations by a common response-basis change. -/
private def conjugateTernaryRule {n : ℕ} (p : Equiv.Perm (Fin 3))
    (σ : Fin (n + 1) → Equiv.Perm (Fin 3)) (d : Fin (n + 1)) : Equiv.Perm (Fin 3) :=
  (p.trans (σ d)).trans p.symm

/-- Conjugation reindexes the Gram matrices by the response-basis change. -/
private theorem ternary_conjugate_rule_gram {n : ℕ} (p : Equiv.Perm (Fin 3))
    (σ : Fin (n + 1) → Equiv.Perm (Fin 3)) (j : Fin (n + 1)) (a b : Fin 3) :
    ternaryShellGram (conjugateTernaryRule p σ) j a b = ternaryShellGram σ j (p a) (p b) := by
  have hBlock (x y : Fin 3) : permutationShellBlock (conjugateTernaryRule p σ) j x y =
      permutationShellBlock σ j (p x) (p y) := by
    simp only [permutationShellBlock, Matrix.of_apply, conjugateTernaryRule, Equiv.trans_apply,
      Equiv.symm_apply_eq]
  simp only [ternaryShellGram, Matrix.mul_apply, Matrix.transpose_apply, hBlock]
  exact Equiv.sum_comp p (fun i =>
    permutationShellBlock σ j i (p a) * permutationShellBlock σ j i (p b))

/-- Reversing the distance order introduces the Walsh sign of the frequency weight. -/
private theorem ternary_reverse_shell_sign :
    ∀ j d : Fin 4, hammingKrawtchouk j d.rev = (-1 : ℤ) ^ j.val * hammingKrawtchouk j d := by
  decide

/-- Reversing the distance order preserves every Gram block. -/
private theorem ternary_reverse_rule_gram (σ : Fin 4 → Equiv.Perm (Fin 3)) (j : Fin 4) :
    ternaryShellGram (σ ∘ Fin.rev) j = ternaryShellGram σ j := by
  have hBlock (a b : Fin 3) : permutationShellBlock (σ ∘ Fin.rev) j a b =
      (-1 : ℤ) ^ j.val * permutationShellBlock σ j a b := by
    simp only [permutationShellBlock, Matrix.of_apply, Function.comp_apply]
    let f (d : Fin 4) := if σ d.rev b = a then hammingKrawtchouk j d else 0
    have h := (Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin 4)) f).symm
    have hRev (d : Fin 4) : Fin.revPerm d = d.rev := rfl
    calc
      _ = ∑ d : Fin 4, if σ d b = a then hammingKrawtchouk j d.rev else 0 := by
        simpa only [f, hRev, Fin.rev_rev] using h
      _ = _ := by
        rw [Finset.mul_sum]
        simp only [ternary_reverse_shell_sign, mul_ite, mul_zero]
  ext a b
  simp only [ternaryShellGram, Matrix.mul_apply, Matrix.transpose_apply, hBlock]
  apply Finset.sum_congr rfl
  intro d _
  have hS : ∀ j : Fin 4, ((-1 : ℤ) ^ j.val) ^ 2 = 1 := by decide
  calc
    _ = ((-1 : ℤ) ^ j.val) ^ 2 *
          (permutationShellBlock σ j d a * permutationShellBlock σ j d b) := by ring
    _ = _ := by rw [hS, one_mul]

/-- The selected representative before conjugating its input and output labels. -/
private def ternaryOrientedRepresentative (code : Fin 6 × Fin 6 × Fin 6) :
    Fin 4 → Equiv.Perm (Fin 3) :=
  let τ := ternaryRepresentativeRule (ternaryRepresentative code)
  if ((ternaryGramIndex code.1)[ternaryCodeOrdinal code]!).2.2
  then normalizeTernaryRule (τ ∘ Fin.rev) else τ

/-- A certificate row verifies all rules with the selected first nonidentity-distance code. -/
private def TernaryCertificateRow (x : Fin 6) : Prop :=
  ∀ k : Fin 6 × Fin 6 × Fin 4 × Fin 3,
    ternaryCodedRule (x, k.1, k.2.1) k.2.2.1 k.2.2.2 =
      conjugateTernaryRule (ternaryBasisChange (x, k.1, k.2.1))
        (ternaryOrientedRepresentative (x, k.1, k.2.1)) k.2.2.1 k.2.2.2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 500000 in
/-- Verifies the certificate row for the zero distance-one code. -/
private theorem ternary_certificate_identity : TernaryCertificateRow 0 := by
  unfold TernaryCertificateRow
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 500000 in
/-- Verifies the certificate row for the one distance-one code. -/
private theorem ternary_certificate_swap_twothree : TernaryCertificateRow 1 := by
  unfold TernaryCertificateRow
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 500000 in
/-- Verifies the certificate row for the two distance-one code. -/
private theorem ternary_certificate_swap_onetwo : TernaryCertificateRow 2 := by
  unfold TernaryCertificateRow
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 500000 in
/-- Verifies the certificate row for the three distance-one code. -/
private theorem ternary_certificate_cycle_forward : TernaryCertificateRow 3 := by
  unfold TernaryCertificateRow
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 500000 in
/-- Verifies the certificate row for the four distance-one code. -/
private theorem ternary_certificate_cycle_backward : TernaryCertificateRow 4 := by
  unfold TernaryCertificateRow
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 500000 in
/-- Verifies the certificate row for the five distance-one code. -/
private theorem ternary_certificate_swap_onethree : TernaryCertificateRow 5 := by
  unfold TernaryCertificateRow
  decide

/-- The finite certificate verifies conjugation and optional distance reversal for
each normalized ternary rule. -/
private theorem ternary_rule_certificate (code : Fin 6 × Fin 6 × Fin 6) :
    ternaryCodedRule code =
      conjugateTernaryRule (ternaryBasisChange code) (ternaryOrientedRepresentative code) := by
  rcases code with ⟨x, y, z⟩
  funext d
  apply Equiv.ext
  intro a
  have h (c : Fin 6) : TernaryCertificateRow c := by
    fin_cases c
    · exact ternary_certificate_identity
    · exact ternary_certificate_swap_twothree
    · exact ternary_certificate_swap_onetwo
    · exact ternary_certificate_cycle_forward
    · exact ternary_certificate_cycle_backward
    · exact ternary_certificate_swap_onethree
  exact h x (y, z, d, a)

/-- All normalized ternary rules realize one of the thirty-three Gram signatures up to
a common permutation of the response input coordinates. -/
private theorem ternary_gram_certificate (code : Fin 6 × Fin 6 × Fin 6) (j : Fin 4)
    (a b : Fin 3) :
    ternaryShellGram (ternaryCodedRule code) j a b =
      ternaryShellGram (ternaryRepresentativeRule (ternaryRepresentative code)) j
        (ternaryBasisChange code a) (ternaryBasisChange code b) := by
  rw [ternary_rule_certificate, ternary_conjugate_rule_gram]
  unfold ternaryOrientedRepresentative
  split
  · rw [normalize_ternary_rule_gram, ternary_reverse_rule_gram]
  · rfl

/-- The integer upper limit for the weighted shell norm sum has denominator ten thousand. -/
private def ternaryLimit (i : Fin 33) : ℕ :=
  if i = 0 then 223370 else 223313

/-- The numerator of the reciprocal of a weight over the common weight product. -/
private def weightProductExcept {s : ℕ} (t : Fin s → ℕ) (j : Fin s) : ℕ :=
  ∏ k ∈ Finset.univ.erase j, t k

/-- The residual certificate after clearing the denominators of the tangent inequality. -/
private def weightedTernaryResidual {s : ℕ} (m t : Fin s → ℕ) (L : ℕ)
    (G : Fin s → Matrix (Fin 3) (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun a b =>
    (if a = b then (2 * (L : ℤ) - ∑ j, (m j : ℤ) * (t j : ℤ)) *
      (∏ j, (t j : ℤ)) else 0) -
    10000 ^ 2 * ∑ j, (m j : ℤ) * (weightProductExcept t j : ℤ) * G j a b

/-- The cleared residual for the three-bit shell multiplicities. -/
private abbrev ternaryResidual := weightedTernaryResidual multiplicityThree

/-- The integer determinant formula used in the symmetric three-by-three test. -/
private def symmetricThreeDet {K : Type*} [CommRing K] (a b c d e f : K) : K :=
  a * d * f + 2 * b * c * e - a * e ^ 2 - d * c ^ 2 - f * b ^ 2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
/-- Each representative has positive tangent weights and a positive-semidefinite certificate
with strictly positive first and second leading minors. -/
private theorem ternary_integer_certificate (i : Fin 33) :
    let A := ternaryResidual (ternaryWeight i) (ternaryLimit i)
      (ternaryShellGram (ternaryRepresentativeRule i))
    (∀ j, 0 < ternaryWeight i j) ∧ 0 < A 0 0 ∧
      0 < A 0 0 * A 1 1 - A 0 1 ^ 2 ∧
        0 ≤ symmetricThreeDet (A 0 0) (A 0 1) (A 0 2) (A 1 1) (A 1 2) (A 2 2) := by
  have h : ∀ i : Fin 33,
      let A := ternaryResidual (ternaryWeight i) (ternaryLimit i)
        (ternaryShellGram (ternaryRepresentativeRule i))
      (∀ j, 0 < ternaryWeight i j) ∧ 0 < A 0 0 ∧
        0 < A 0 0 * A 1 1 - A 0 1 ^ 2 ∧
          0 ≤ symmetricThreeDet (A 0 0) (A 0 1) (A 0 2) (A 1 1) (A 1 2) (A 2 2) := by
    decide
  exact h i


/-- The real quadratic form of a three-dimensional matrix. -/
private def quadraticThree (A : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) : ℝ :=
  ∑ a, ∑ b, A a b * v a * v b

/-- The squared norm for a real integer matrix acting on complex amplitudes is the sum of
its Gram quadratic forms on the real and imaginary parts. -/
private theorem integer_block_magnitude_sq (A : Matrix (Fin 3) (Fin 3) ℤ)
    (ψ : Fin 3 → ℂ) :
    ‖(WithLp.toLp 2 (A.map (fun m => (m : ℂ)) *ᵥ ψ) : EuclideanSpace ℂ (Fin 3))‖ ^ 2 =
      quadraticThree ((Aᵀ * A).map (fun m => (m : ℝ))) (fun a => (ψ a).re) +
      quadraticThree ((Aᵀ * A).map (fun m => (m : ℝ))) (fun a => (ψ a).im) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.sq_norm,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, sub_zero,
    quadraticThree, Matrix.mul_apply, Matrix.transpose_apply,
    Int.cast_add, Int.cast_mul, Fin.sum_univ_three]
  ring

/-- Each actual shell obeys the complex Gram quadratic form identity. -/
private theorem permutation_shell_magnitude_sq {n : ℕ} (σ : Fin (n + 1) → Equiv.Perm (Fin 3))
    (ψ : Fin 3 → ℂ) (j : Fin (n + 1)) :
    permutationShellMagnitude σ ψ j ^ 2 =
      quadraticThree ((ternaryShellGram σ j).map (fun m => (m : ℝ))) (fun a => (ψ a).re) +
      quadraticThree ((ternaryShellGram σ j).map (fun m => (m : ℝ))) (fun a => (ψ a).im) :=
  integer_block_magnitude_sq (permutationShellBlock σ j) ψ

/-- A coordinate permutation preserves a quadratic form with the corresponding reindexing. -/
private theorem quadratic_three_reindex (A : Matrix (Fin 3) (Fin 3) ℝ)
    (p : Equiv.Perm (Fin 3)) (v : Fin 3 → ℝ) :
    quadraticThree (A.submatrix p p) v = quadraticThree A (v ∘ p.symm) := by
  unfold quadraticThree
  let f (ab : Fin 3 × Fin 3) := A ab.1 ab.2 * v (p.symm ab.1) * v (p.symm ab.2)
  have h := Equiv.sum_comp (Equiv.prodCongr p p) f
  simpa only [Fintype.sum_prod_type, f, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
    Equiv.symm_apply_apply,
    Matrix.submatrix_apply, Function.comp_apply] using h

/-- Relabeling the response input transports the shell score when all Gram matrices agree. -/
private theorem ternary_score_of_gram_reindex {n : ℕ} (σ τ : Fin (n + 1) → Equiv.Perm (Fin 3))
    (p : Equiv.Perm (Fin 3))
    (h : ∀ j a b, ternaryShellGram σ j a b = ternaryShellGram τ j (p a) (p b))
    (ψ : Fin 3 → ℂ) :
    permutationWalshScore σ ψ = permutationWalshScore τ (ψ ∘ p.symm) := by
  unfold permutationWalshScore
  congr 2
  apply Finset.sum_congr rfl
  intro w _
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change permutationShellMagnitude σ ψ (hammingShell w) ^ 2 =
    permutationShellMagnitude τ (ψ ∘ p.symm) (hammingShell w) ^ 2
  rw [permutation_shell_magnitude_sq, permutation_shell_magnitude_sq]
  have hm : (ternaryShellGram σ (hammingShell w)).map (fun m => (m : ℝ)) =
      (((ternaryShellGram τ (hammingShell w)).map (fun m => (m : ℝ))).submatrix p p) := by
    ext a b
    exact congrArg (fun m : ℤ => (m : ℝ)) (h (hammingShell w) a b)
  rw [hm, quadratic_three_reindex, quadratic_three_reindex]
  rfl

/-- Normalization is invariant under permuting the response input coordinates. -/
private theorem normalized_ternary_reindex (p : Equiv.Perm (Fin 3)) {ψ : Fin 3 → ℂ}
    (hψ : Normalized ψ) : Normalized (ψ ∘ p) := by
  unfold Normalized at hψ ⊢
  exact (Equiv.sum_comp p (fun a => ‖ψ a‖ ^ 2)).trans hψ

/-- The integral residual is symmetric because each Gram matrix is symmetric. -/
private theorem ternary_residual_symm (t : Fin 4 → ℕ) (L : ℕ)
    (σ : Fin 4 → Equiv.Perm (Fin 3)) (a b : Fin 3) :
    ternaryResidual t L (ternaryShellGram σ) a b =
      ternaryResidual t L (ternaryShellGram σ) b a := by
  simp only [ternaryResidual, weightedTernaryResidual, Matrix.of_apply, eq_comm (a := a) (b := b),
    ternaryShellGram, Matrix.mul_apply, Matrix.transpose_apply]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

/-- Signed completion of squares for a symmetric three-by-three matrix with positive first
and second leading minors and a nonnegative determinant. -/
private theorem quadratic_three_of_minors (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hSymm : ∀ a b, A a b = A b a)
    (hA : 0 < A 0 0) (hD : 0 < A 0 0 * A 1 1 - A 0 1 ^ 2)
    (hDet : 0 ≤ symmetricThreeDet (A 0 0) (A 0 1) (A 0 2) (A 1 1) (A 1 2) (A 2 2))
    (v : Fin 3 → ℝ) : 0 ≤ quadraticThree A v := by
  let a := A 0 0
  let b := A 0 1
  let c := A 0 2
  let d := A 1 1
  let e := A 1 2
  let f := A 2 2
  let D := a * d - b ^ 2
  let Q := symmetricThreeDet a b c d e f
  let x := v 0
  let y := v 1
  let z := v 2
  have hForm :
      a * D * quadraticThree A v =
        D * (a * x + b * y + c * z) ^ 2 + (D * y + (a * e - b * c) * z) ^ 2 +
          a * Q * z ^ 2 := by
    simp only [a, b, c, d, e, f, D, Q, x, y, z, quadraticThree, Fin.sum_univ_three,
      symmetricThreeDet, hSymm 1 0, hSymm 2 0, hSymm 2 1]
    ring
  have haD : 0 < a * D := mul_pos hA hD
  apply nonneg_of_mul_nonneg_right _ haD
  rw [hForm]
  exact add_nonneg (add_nonneg (mul_nonneg hD.le (sq_nonneg _)) (sq_nonneg _))
    (mul_nonneg (mul_nonneg hA.le hDet) (sq_nonneg _))

/-- The integer certificate's real quadratic form is nonnegative on every vector. -/
private theorem integer_residual_quadratic_nonneg (i : Fin 33) (v : Fin 3 → ℝ) :
    0 ≤ quadraticThree
      ((ternaryResidual (ternaryWeight i) (ternaryLimit i)
        (ternaryShellGram (ternaryRepresentativeRule i))).map (fun z => (z : ℝ))) v := by
  let A := ternaryResidual (ternaryWeight i) (ternaryLimit i)
    (ternaryShellGram (ternaryRepresentativeRule i))
  obtain ⟨_, hA, hD, hDet⟩ := ternary_integer_certificate i
  change 0 ≤ quadraticThree (A.map (fun z => (z : ℝ))) v
  apply quadratic_three_of_minors
  · intro a b
    exact congrArg (fun z : ℤ => (z : ℝ)) (ternary_residual_symm _ _ _ a b)
  · simpa only [Matrix.map_apply, Int.cast_pos] using hA
  · have h := (Int.cast_pos (R := ℝ)).mpr hD
    simpa only [Matrix.map_apply, Int.cast_sub, Int.cast_mul, Int.cast_pow] using h
  · have h := Int.cast_nonneg (R := ℝ) hDet
    simpa only [Matrix.map_apply, symmetricThreeDet, Int.cast_add, Int.cast_sub,
      Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using h

/-- A sum indexed by data words is its weighted sum over the four actual three-bit shells. -/
private theorem sum_three_shells {K : Type*} [AddCommMonoid K] (f : Fin 4 → K) :
    (∑ w : Word 3, f (hammingShell w)) = ∑ j : Fin 4, multiplicityThree j • f j := by
  rw [← Finset.sum_fiberwise' Finset.univ hammingShell f]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_const, three_shell_card]

/-- The source Walsh objective is the square of the weighted shell norm sum divided by 512. -/
private theorem three_bit_walsh_score_eq (σ : Fin 4 → Equiv.Perm (Fin 3)) (ψ : Fin 3 → ℂ) :
    permutationWalshScore σ ψ =
      (∑ j : Fin 4, (multiplicityThree j : ℝ) * permutationShellMagnitude σ ψ j) ^ 2 / 512 := by
  unfold permutationWalshScore
  rw [sum_three_shells (permutationShellMagnitude σ ψ)]
  simp only [nsmul_eq_mul, show ((2 : ℝ) ^ 3) ^ 3 = 512 by norm_num]


/-- The real residual is the cleared integer residual divided by a positive common factor. -/
private theorem weighted_ternary_residual_entry_real {s : ℕ} (m t : Fin s → ℕ) (L : ℕ)
    (G : Fin s → Matrix (Fin 3) (Fin 3) ℤ) (ht : ∀ j, 0 < t j) (a b : Fin 3) :
    ((weightedTernaryResidual m t L G a b : ℤ) : ℝ) =
      ((∏ j, (t j : ℝ)) * 10000) *
        ((if a = b then 2 * (L / (10000 : ℝ)) -
          ∑ j, (m j : ℝ) * (t j / (10000 : ℝ)) else 0) -
          ∑ j, (m j : ℝ) * (G j a b : ℝ) / (t j / (10000 : ℝ))) := by
  have hP (j : Fin s) :
      (t j : ℝ) * (weightProductExcept t j : ℝ) = ∏ k, (t k : ℝ) := by
    have hh : t j * weightProductExcept t j = ∏ k, t k :=
      Finset.mul_prod_erase Finset.univ t (Finset.mem_univ j)
    exact_mod_cast hh
  simp only [weightedTernaryResidual, Matrix.of_apply, Int.cast_ite, Int.cast_mul, Int.cast_sub,
    Int.cast_zero, Int.cast_sum, Int.cast_prod, Int.cast_natCast, Int.cast_ofNat, Int.cast_pow,
    mul_sub, Finset.mul_sum]
  congr 1
  · split_ifs
    · simp_rw [← mul_div_assoc, ← Finset.sum_div]
      ring
    · simp
  · apply Finset.sum_congr rfl
    intro j _
    rw [← hP j]
    field_simp [(Nat.cast_pos.mpr (ht j) : (0 : ℝ) < (t j : ℝ)).ne']

/-- The algebraic cleared-residual identity at the three-bit multiplicities. -/
private theorem ternary_residual_entry_real (t : Fin 4 → ℕ) (L : ℕ)
    (G : Fin 4 → Matrix (Fin 3) (Fin 3) ℤ) (ht : ∀ j, 0 < t j) (a b : Fin 3) :
    ((ternaryResidual t L G a b : ℤ) : ℝ) =
      ((∏ j, (t j : ℝ)) * 10000) *
        ((if a = b then 2 * (L / (10000 : ℝ)) -
          ∑ j, (multiplicityThree j : ℝ) * (t j / (10000 : ℝ)) else 0) -
          ∑ j, (multiplicityThree j : ℝ) * (G j a b : ℝ) / (t j / (10000 : ℝ))) :=
  weighted_ternary_residual_entry_real multiplicityThree t L G ht a b

/-- Clearing the denominators gives exactly the weighted residual quadratic form. -/
private theorem ternary_residual_form_real (t : Fin 4 → ℕ) (L : ℕ)
    (G : Fin 4 → Matrix (Fin 3) (Fin 3) ℤ) (ht : ∀ j, 0 < t j) (v : Fin 3 → ℝ) :
    quadraticThree ((ternaryResidual t L G).map (fun z => (z : ℝ))) v =
      ((∏ j, (t j : ℝ)) * 10000) *
        ((2 * (L / (10000 : ℝ)) -
          ∑ j, (multiplicityThree j : ℝ) * (t j / (10000 : ℝ))) * (∑ a, v a ^ 2) -
          ∑ j, (multiplicityThree j : ℝ) *
            quadraticThree ((G j).map (fun z => (z : ℝ))) v / (t j / (10000 : ℝ))) := by
  unfold quadraticThree
  simp_rw [Matrix.map_apply, ternary_residual_entry_real t L G ht]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four]
  norm_num; ring

/-- The real and imaginary coordinates together have unit squared mass. -/
private theorem normalized_real_imag_mass (ψ : Fin 3 → ℂ) (hψ : Normalized ψ) :
    (∑ a, (ψ a).re ^ 2) + (∑ a, (ψ a).im ^ 2) = 1 := by
  unfold Normalized at hψ
  rw [← Finset.sum_add_distrib]
  convert hψ using 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The matrix certificates bound the sum of the tangent intercept and quadratic part. -/
private theorem ternary_tangent_bound (i : Fin 33) (ψ : Fin 3 → ℂ) (hψ : Normalized ψ) :
    let q (j : Fin 4) := (ternaryWeight i j : ℝ) / 10000
    (∑ j, (multiplicityThree j : ℝ) * q j) +
        (∑ j, (multiplicityThree j : ℝ) *
          permutationShellMagnitude (ternaryRepresentativeRule i) ψ j ^ 2 / q j) ≤
      2 * (ternaryLimit i / (10000 : ℝ)) := by
  let t := ternaryWeight i
  let L := ternaryLimit i
  let σ := ternaryRepresentativeRule i
  let G := ternaryShellGram σ
  let q (j : Fin 4) := (t j : ℝ) / 10000
  let coeff := 2 * (L / (10000 : ℝ)) - ∑ j, (multiplicityThree j : ℝ) * q j
  let scale := (∏ j, (t j : ℝ)) * 10000
  have ht : ∀ j, 0 < t j := (ternary_integer_certificate i).1
  have hscale : 0 < scale :=
    mul_pos (Finset.prod_pos (fun j _ => Nat.cast_pos.mpr (ht j))) (by norm_num)
  let Q (v : Fin 3 → ℝ) :=
    ∑ j, (multiplicityThree j : ℝ) * quadraticThree ((G j).map (fun z => (z : ℝ))) v / q j
  have hquad (v : Fin 3 → ℝ) : 0 ≤ coeff * (∑ a, v a ^ 2) - Q v := by
    have h := integer_residual_quadratic_nonneg i v
    rw [ternary_residual_form_real t L G ht] at h
    exact nonneg_of_mul_nonneg_right h hscale
  let vr (a : Fin 3) := (ψ a).re
  let vi (a : Fin 3) := (ψ a).im
  have hsum : Q vr + Q vi =
      ∑ j, (multiplicityThree j : ℝ) * permutationShellMagnitude σ ψ j ^ 2 / q j := by
    unfold Q
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [permutation_shell_magnitude_sq]
    ring
  have htotal := add_nonneg (hquad vr) (hquad vi)
  have hmass : (∑ a, vr a ^ 2) + (∑ a, vi a ^ 2) = 1 :=
    normalized_real_imag_mass ψ hψ
  have hh : 0 ≤ coeff * ((∑ a, vr a ^ 2) + (∑ a, vi a ^ 2)) - (Q vr + Q vi) := by
    linarith only [htotal]
  rw [hmass, mul_one, hsum] at hh
  exact le_sub_iff_add_le'.mp (sub_nonneg.mp hh)

/-- Weighted Cauchy–Schwarz and the arithmetic–geometric mean turn the tangent certificate
into a bound on the squared shell norm sum. -/
private theorem shell_sum_le_of_tangent {s : ℕ} (mult : Fin s → ℕ)
    (hMult : ∀ j, 0 < mult j) (u q : Fin s → ℝ)
    (hq : ∀ j, 0 < q j) (L : ℝ)
    (hBound : (∑ j, (mult j : ℝ) * q j) +
      (∑ j, (mult j : ℝ) * u j ^ 2 / q j) ≤ 2 * L) :
    (∑ j, (mult j : ℝ) * u j) ^ 2 ≤ L ^ 2 := by
  let m (j : Fin s) : ℝ := mult j
  let A := ∑ j, m j * q j
  let B := ∑ j, m j * u j ^ 2 / q j
  let a (j : Fin s) := Real.sqrt (m j * q j)
  let b (j : Fin s) := m j * u j / a j
  have hm (j : Fin s) : 0 < m j := Nat.cast_pos.mpr (hMult j)
  have ha (j : Fin s) : 0 < a j := Real.sqrt_pos.mpr (mul_pos (hm j) (hq j))
  have haSq (j : Fin s) : a j ^ 2 = m j * q j := Real.sq_sqrt (mul_pos (hm j) (hq j)).le
  have hpair (j : Fin s) : a j * b j = m j * u j := by
    dsimp only [b]
    field_simp [(ha j).ne']
  have hbSq (j : Fin s) : b j ^ 2 = m j * u j ^ 2 / q j := by
    rw [show b j = m j * u j / a j from rfl, div_pow, haSq]
    field_simp [(hm j).ne', (hq j).ne']
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  simp_rw [hpair, haSq, hbSq] at hCS
  change (∑ j, m j * u j) ^ 2 ≤ _
  have hnonneg : 0 ≤ A + B := by
    exact add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hm j).le (hq j).le)
      (Finset.sum_nonneg fun j _ => div_nonneg (mul_nonneg (hm j).le (sq_nonneg _)) (hq j).le)
  have hAB : A + B ≤ 2 * L := hBound
  have hA2 := pow_le_pow_left₀ hnonneg hAB 2
  change (∑ j, m j * u j) ^ 2 ≤ A * B at hCS
  exact hCS.trans (by nlinarith only [hA2, sq_nonneg (A - B)])

/-- The tangent bound specialized to the three-bit weights. -/
private theorem sq_weighted_shell_bound (u q : Fin 4 → ℝ)
    (hq : ∀ j, 0 < q j) (L : ℝ)
    (hBound : (∑ j, (multiplicityThree j : ℝ) * q j) +
      (∑ j, (multiplicityThree j : ℝ) * u j ^ 2 / q j) ≤ 2 * L) :
    (∑ j, (multiplicityThree j : ℝ) * u j) ^ 2 ≤ L ^ 2 :=
  shell_sum_le_of_tangent multiplicityThree (by decide) u q hq L hBound

/-- Each certified Gram representative satisfies its claimed exact rational bound. -/
private theorem ternary_representative_score_le (i : Fin 33) (ψ : Fin 3 → ℂ)
    (hψ : Normalized ψ) :
    permutationWalshScore (ternaryRepresentativeRule i) ψ ≤
      (ternaryLimit i / (10000 : ℝ)) ^ 2 / 512 := by
  rw [three_bit_walsh_score_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sq_weighted_shell_bound _ (fun j => (ternaryWeight i j : ℝ) / 10000)
    (fun j => div_pos (Nat.cast_pos.mpr ((ternary_integer_certificate i).1 j)) (by norm_num))
    _ (ternary_tangent_bound i ψ hψ)


/-- The integer response ratios for a witness in the source ternary rule. -/
def ternaryWitnessInteger (j : Fin 3) : ℤ := ![-4, -15, 19] j

/-- A normalized response giving a rigorous lower bound for the source ternary rule. -/
noncomputable def threeBitTernaryWitness : Fin 3 → ℂ :=
  (((Real.sqrt 602 : ℝ) : ℂ)⁻¹) • fun j => (ternaryWitnessInteger j : ℂ)

/-- The squared norm of the response's scalar normalization. -/
private theorem ternary_witness_scale_sq :
    ‖((Real.sqrt 602 : ℝ) : ℂ)⁻¹‖ ^ 2 = 1 / 602 := by
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num), one_div]

/-- The witness is a unit vector in the three-dimensional response space. -/
theorem three_bit_ternary_witness_normalized : Normalized threeBitTernaryWitness := by
  unfold Normalized threeBitTernaryWitness
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ternary_witness_scale_sq,
    Fin.sum_univ_three, ternaryWitnessInteger]
  norm_num

/-- The integer squared norm in each of the four witness shells before normalization. -/
private def ternaryWitnessShellSq (j : Fin 4) : ℤ := ![8702, 4934, 3302, 5118] j

/-- Each shell's unnormalized squared norm has the stated integer value. -/
private theorem witness_integer_shell_sq :
    ∀ j : Fin 4, (∑ a : Fin 3,
      ((permutationShellBlock threeBitPrintedTernaryRule j *ᵥ ternaryWitnessInteger) a) ^ 2) =
        ternaryWitnessShellSq j := by decide

/-- The witness shell norm squared is the integer certificate divided by the normalization mass. -/
private theorem ternary_witness_magnitude_sq (j : Fin 4) :
    permutationShellMagnitude threeBitPrintedTernaryRule threeBitTernaryWitness j ^ 2 =
      (ternaryWitnessShellSq j : ℝ) / 602 := by
  unfold permutationShellMagnitude permutationShellResponse threeBitTernaryWitness
  rw [Matrix.mulVec_smul, WithLp.toLp_smul, norm_smul, mul_pow, ternary_witness_scale_sq,
    EuclideanSpace.norm_sq_eq]
  have hCol (a : Fin 3) :
      (((permutationShellBlock threeBitPrintedTernaryRule j).map (fun z => (z : ℂ))) *ᵥ
        (fun k => (ternaryWitnessInteger k : ℂ))) a =
      ((permutationShellBlock threeBitPrintedTernaryRule j *ᵥ ternaryWitnessInteger) a : ℂ) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
  change (1 / 602 : ℝ) * (∑ a : Fin 3,
    ‖(((permutationShellBlock threeBitPrintedTernaryRule j).map (fun z => (z : ℂ))) *ᵥ
      (fun k => (ternaryWitnessInteger k : ℂ))) a‖ ^ 2) = _
  simp_rw [hCol, Complex.norm_intCast, sq_abs]
  have h := congrArg (fun z : ℤ => (z : ℝ)) (witness_integer_shell_sq j)
  simp only [Int.cast_sum, Int.cast_pow] at h
  rw [h]
  ring

/-- Rational lower approximations to the four witness shell norms. -/
private def ternaryWitnessRoots (j : Fin 4) : ℕ := ![38019, 28628, 23420, 29157] j

/-- The rational approximations are certified by squaring in the integers. -/
private theorem ternary_witness_root_integer_bound :
    ∀ j : Fin 4, 602 * (ternaryWitnessRoots j : ℤ) ^ 2 ≤
      10000 ^ 2 * ternaryWitnessShellSq j := by decide

/-- Transfers a witness root bound exactly to the real numbers. -/
private theorem ternary_root_sq_of_integer_bound (r : ℕ) (v : ℤ)
    (h : 602 * (r : ℤ) ^ 2 ≤ 10000 ^ 2 * v) :
    (r / (10000 : ℝ)) ^ 2 ≤ (v : ℝ) / 602 := by
  have hh := (Int.cast_le (R := ℝ)).mpr h
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] at hh
  rw [div_pow]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 10000 ^ 2)).2
  rw [mul_comm ((v : ℝ) / 602), ← mul_div_assoc]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 602)).2
  linarith only [hh]

/-- The source assignment's witness exceeds the upper bound for every competing Gram class. -/
private theorem ternary_witness_score_gt :
    487 / 500 < permutationWalshScore threeBitPrintedTernaryRule threeBitTernaryWitness := by
  have hRoot (j : Fin 4) : (ternaryWitnessRoots j / (10000 : ℝ)) ≤
      permutationShellMagnitude threeBitPrintedTernaryRule threeBitTernaryWitness j := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    change (ternaryWitnessRoots j / (10000 : ℝ)) ^ 2 ≤
      permutationShellMagnitude threeBitPrintedTernaryRule threeBitTernaryWitness j ^ 2
    rw [ternary_witness_magnitude_sq]
    exact ternary_root_sq_of_integer_bound _ _ (ternary_witness_root_integer_bound j)
  rw [three_bit_walsh_score_eq]
  have hS : ∑ j : Fin 4, (multiplicityThree j : ℝ) * (ternaryWitnessRoots j / (10000 : ℝ)) =
      (223320 : ℝ) / 10000 := by
    norm_num [Fin.sum_univ_four, multiplicityThree, ternaryWitnessRoots]
  have hWeighted := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    mul_le_mul_of_nonneg_left (hRoot j) (Nat.cast_nonneg (multiplicityThree j))
  rw [hS] at hWeighted
  refine lt_of_lt_of_le (show (487 : ℝ) / 500 < ((223320 : ℝ) / 10000) ^ 2 / 512 by norm_num) ?_
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hWeighted 2) (by norm_num)

/-- The unnormalized oracle's score is the optimized score of one Gram representative,
with the response input changed by a permutation. -/
private theorem ternary_representative_score_transport (σ : Fin 4 → Equiv.Perm (Fin 3))
    (ψ : Fin 3 → ℂ) (hψ : Normalized ψ) :
    ∃ (i : Fin 33) (ψ' : Fin 3 → ℂ), Normalized ψ' ∧
      permutationWalshScore σ ψ = permutationWalshScore (ternaryRepresentativeRule i) ψ' := by
  obtain ⟨code, hCode⟩ := normalized_ternary_rule_coded σ
  refine ⟨ternaryRepresentative code, ψ ∘ (ternaryBasisChange code).symm,
    normalized_ternary_reindex _ hψ, ?_⟩
  apply ternary_score_of_gram_reindex σ _ _
  intro j a b
  rw [← normalize_ternary_rule_gram σ j, hCode]
  exact ternary_gram_certificate code j a b

/-- Every three-bit ternary rule and normalized response has fixed-response optimum below the
rounding upper endpoint 0.9745. -/
theorem three_bit_ternary_walsh_upper (σ : Fin 4 → Equiv.Perm (Fin 3)) (ψ : Fin 3 → ℂ)
    (hψ : Normalized ψ) : permutationWalshScore σ ψ < 1949 / 2000 := by
  obtain ⟨i, φ, hφ, he⟩ := ternary_representative_score_transport σ ψ hψ
  rw [he]
  refine (ternary_representative_score_le i φ hφ).trans_lt ?_
  by_cases hi : i = 0 <;> norm_num [ternaryLimit, hi]

/-- The global three-bit ternary bound for the paper's final-unitary and data-label readout. -/
theorem three_bit_ternary_projective_upper (σ : Fin 4 → Equiv.Perm (Fin 3)) (ψ : Fin 3 → ℂ)
    (hψ : Normalized ψ) (U : Matrix (Word 3 × Fin 3) (Word 3 × Fin 3) ℂ)
    (hU : U ∈ Matrix.unitaryGroup _ _) : permutationReadoutSuccess σ ψ U < 1949 / 2000 :=
  ((three_bit_permutation_readout_optimal σ ψ).1 U hU).trans_lt
    (three_bit_ternary_walsh_upper σ ψ hψ)

/-- The printed nonabelian assignment has a normalized response and a final unitary giving
strictly more than 0.974 success. -/
theorem three_bit_ternary_printed_lower :
    ∃ U : Matrix (Word 3 × Fin 3) (Word 3 × Fin 3) ℂ, U ∈ Matrix.unitaryGroup _ _ ∧
      487 / 500 < permutationReadoutSuccess threeBitPrintedTernaryRule threeBitTernaryWitness U := by
  obtain ⟨U, hU, he⟩ := (three_bit_permutation_readout_optimal
    threeBitPrintedTernaryRule threeBitTernaryWitness).2
  refine ⟨U, hU, ?_⟩
  rw [he]
  exact ternary_witness_score_gt

/-- The printed rule dominates every competitor after optimizing over its response and readout.
Every distinct Gram class is strictly below the printed rule's explicit witness. -/
theorem three_bit_ternary_printed_rule_dominates (σ : Fin 4 → Equiv.Perm (Fin 3)) (ψ : Fin 3 → ℂ)
    (hψ : Normalized ψ) (U : Matrix (Word 3 × Fin 3) (Word 3 × Fin 3) ℂ)
    (hU : U ∈ Matrix.unitaryGroup _ _) :
    ∃ (φ : Fin 3 → ℂ) (V : Matrix (Word 3 × Fin 3) (Word 3 × Fin 3) ℂ),
      Normalized φ ∧ V ∈ Matrix.unitaryGroup _ _ ∧
      permutationReadoutSuccess σ ψ U ≤ permutationReadoutSuccess threeBitPrintedTernaryRule φ V := by
  have hOpt := (three_bit_permutation_readout_optimal σ ψ).1 U hU
  obtain ⟨i, φ, hφ, he⟩ := ternary_representative_score_transport σ ψ hψ
  rw [he] at hOpt
  by_cases hi : i = 0
  · rw [hi, ternary_representative_zero] at hOpt
    obtain ⟨V, hV, hr⟩ := (three_bit_permutation_readout_optimal threeBitPrintedTernaryRule φ).2
    exact ⟨φ, V, hφ, hV, hOpt.trans_eq hr.symm⟩
  · have h := ternary_representative_score_le i φ hφ
    have hnum : (ternaryLimit i / (10000 : ℝ)) ^ 2 / 512 < 487 / 500 := by
      norm_num [ternaryLimit, hi]
    obtain ⟨V, hV, hr⟩ := three_bit_ternary_printed_lower
    exact ⟨threeBitTernaryWitness, V, three_bit_ternary_witness_normalized, hV,
      ((hOpt.trans h).trans_lt (hnum.trans hr)).le⟩


/-- The ternary Walsh objective is a continuous function of the complex response. -/
private theorem ternary_walsh_score_continuous {n : ℕ} (σ : Fin (n + 1) → Equiv.Perm (Fin 3)) :
    Continuous (fun x : EuclideanSpace ℂ (Fin 3) => permutationWalshScore σ (WithLp.ofLp x)) := by
  have hterm (j : Fin (n + 1)) (b : Fin 3) :
      Continuous (fun x : EuclideanSpace ℂ (Fin 3) =>
        permutationShellResponse σ (WithLp.ofLp x) j b) := by
    simp only [permutationShellResponse, Matrix.mulVec, dotProduct, Matrix.map_apply]
    exact continuous_finsetSum _ fun k _ =>
      continuous_const.mul (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℂ) k)
  have hm (j : Fin (n + 1)) : Continuous (fun x : EuclideanSpace ℂ (Fin 3) =>
      permutationShellMagnitude σ (WithLp.ofLp x) j) := by
    simp only [permutationShellMagnitude, EuclideanSpace.norm_eq]
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun b _ => ((hterm j b).norm).pow 2)
  unfold permutationWalshScore
  exact ((continuous_finsetSum _ fun w _ => hm (hammingShell w)).pow 2).div_const _

/-- The printed three-bit ternary assignment attains a global maximum over all distance
permutation assignments, normalized responses, and final unitaries. This success is
strictly between 0.974 and 0.9745 under the uniform prior. -/
theorem three_bit_ternary_printed_global_maximum :
    ∃ (φ : Fin 3 → ℂ) (V : Matrix (Word 3 × Fin 3) (Word 3 × Fin 3) ℂ),
      Normalized φ ∧ V ∈ Matrix.unitaryGroup _ _ ∧
      487 / 500 < permutationReadoutSuccess threeBitPrintedTernaryRule φ V ∧
      permutationReadoutSuccess threeBitPrintedTernaryRule φ V < 1949 / 2000 ∧
      ∀ (σ : Fin 4 → Equiv.Perm (Fin 3)) (ψ : Fin 3 → ℂ),
        Normalized ψ → ∀ (U : Matrix (Word 3 × Fin 3) (Word 3 × Fin 3) ℂ),
          U ∈ Matrix.unitaryGroup _ _ →
          permutationReadoutSuccess σ ψ U ≤
            permutationReadoutSuccess threeBitPrintedTernaryRule φ V := by
  let E := EuclideanSpace ℂ (Fin 3)
  have norm_iff (x : E) : Normalized (WithLp.ofLp x) ↔ x ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    unfold Normalized
    rw [← show ‖x‖ ^ 2 = ∑ i, ‖(WithLp.ofLp x) i‖ ^ 2 from EuclideanSpace.norm_sq_eq _]
    simpa only [one_pow] using (sq_eq_sq₀ (norm_nonneg x) (by norm_num : (0 : ℝ) ≤ 1))
  have hn : (Metric.sphere (0 : E) 1).Nonempty :=
    ⟨WithLp.toLp 2 threeBitTernaryWitness, (norm_iff _).1 three_bit_ternary_witness_normalized⟩
  obtain ⟨x, hx, hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn hn
    (ternary_walsh_score_continuous threeBitPrintedTernaryRule).continuousOn
  let φ := WithLp.ofLp x
  have hφ : Normalized φ := (norm_iff x).2 hx
  obtain ⟨V, hV, he⟩ := (three_bit_permutation_readout_optimal threeBitPrintedTernaryRule φ).2
  have hmax' (ψ : Fin 3 → ℂ) (hψ : Normalized ψ) :
      permutationWalshScore threeBitPrintedTernaryRule ψ ≤
        permutationReadoutSuccess threeBitPrintedTernaryRule φ V := by
    rw [he]
    exact hmax ((norm_iff (WithLp.toLp 2 ψ)).1 hψ)
  refine ⟨φ, V, hφ, hV,
    ternary_witness_score_gt.trans_le (hmax' _ three_bit_ternary_witness_normalized),
    three_bit_ternary_projective_upper _ φ hφ V hV, ?_⟩
  intro σ ψ hψ U hU
  obtain ⟨η, T, hη, hT, hdom⟩ := three_bit_ternary_printed_rule_dominates σ ψ hψ U hU
  exact hdom.trans (((three_bit_permutation_readout_optimal _ η).1 T hT).trans (hmax' η hη))


/-- The printed five-bit ternary oracle in [MeyerPommersheim2009], §6, p. 12,
in distance order from zero through five. -/
def fiveBitPrintedTernaryRule : Fin 6 → Equiv.Perm (Fin 3) :=
  ![Equiv.refl _, (Equiv.swap 1 2).trans (Equiv.swap 0 1),
    (Equiv.swap 0 1).trans (Equiv.swap 1 2), Equiv.swap 0 1,
    Equiv.refl _, (Equiv.swap 1 2).trans (Equiv.swap 0 1)]

/-- Combines integer real and imaginary response coordinates. -/
def integerComplexResponse (rePart imPart : Fin 3 → ℤ) : Fin 3 → ℂ :=
  fun a => (rePart a : ℂ) + Complex.I * (imPart a : ℂ)

/-- The squared mass of an integer response vector. -/
def integerResponseMass (rePart imPart : Fin 3 → ℤ) : ℤ :=
  ∑ a, (rePart a ^ 2 + imPart a ^ 2)

/-- Normalizes the integer coordinates of a complex response. -/
noncomputable def normalizedIntegerResponse (rePart imPart : Fin 3 → ℤ) : Fin 3 → ℂ :=
  (((Real.sqrt (integerResponseMass rePart imPart : ℝ) : ℝ) : ℂ)⁻¹) •
    integerComplexResponse rePart imPart

/-- The exact squared complex amplitude obtained from two integer coordinates. -/
private theorem integer_complex_response_norm_sq (a b : ℤ) :
    ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ 2 = ((a ^ 2 + b ^ 2 : ℤ) : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    mul_zero, sub_zero, zero_add, add_zero, Int.cast_add, Int.cast_pow]
  ring

/-- The sum of squared complex amplitudes is the integer coordinate mass. -/
private theorem integer_complex_response_mass (x y : Fin 3 → ℤ) :
    (∑ a, ‖integerComplexResponse x y a‖ ^ 2) = (integerResponseMass x y : ℝ) := by
  unfold integerResponseMass integerComplexResponse
  rw [Int.cast_sum]
  exact Finset.sum_congr rfl (fun a _ => integer_complex_response_norm_sq (x a) (y a))

/-- The reciprocal square root contributes the inverse of the positive response mass. -/
private theorem integer_response_scale_sq (m : ℤ) (hm : 0 < m) :
    ‖((Real.sqrt (m : ℝ) : ℝ) : ℂ)⁻¹‖ ^ 2 = (m : ℝ)⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt ((Int.cast_pos.mpr hm : (0 : ℝ) < m).le)]

/-- Dividing by the square root of the integer mass produces a unit response. -/
theorem normalized_integer_response (x y : Fin 3 → ℤ) (hm : 0 < integerResponseMass x y) :
    Normalized (normalizedIntegerResponse x y) := by
  unfold Normalized normalizedIntegerResponse
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  rw [integer_response_scale_sq _ hm, integer_complex_response_mass,
    inv_mul_cancel₀ (Int.cast_pos.mpr hm : (0 : ℝ) < integerResponseMass x y).ne']

/-- Integer response matrices act separately on the real and imaginary coordinates. -/
private theorem integer_shell_mul (B : Matrix (Fin 3) (Fin 3) ℤ) (x y : Fin 3 → ℤ) :
    B.map (fun z => (z : ℂ)) *ᵥ integerComplexResponse x y =
      integerComplexResponse (B *ᵥ x) (B *ᵥ y) := by
  funext a
  simp only [integerComplexResponse, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Fin.sum_univ_three, Int.cast_add, Int.cast_mul]
  ring

/-- The squared response-shell norm is the integer shell mass divided by the input mass. -/
private theorem normalized_integer_shell_sq {n : ℕ} (σ : Fin (n + 1) → Equiv.Perm (Fin 3))
    (x y : Fin 3 → ℤ) (hm : 0 < integerResponseMass x y) (j : Fin (n + 1)) :
    permutationShellMagnitude σ (normalizedIntegerResponse x y) j ^ 2 =
      (integerResponseMass (permutationShellBlock σ j *ᵥ x) (permutationShellBlock σ j *ᵥ y) : ℝ) /
        (integerResponseMass x y : ℝ) := by
  unfold permutationShellMagnitude permutationShellResponse normalizedIntegerResponse
  rw [Matrix.mulVec_smul, integer_shell_mul, WithLp.toLp_smul, norm_smul, mul_pow,
    integer_response_scale_sq _ hm]
  rw [EuclideanSpace.norm_sq_eq]
  change _ * (∑ a, ‖integerComplexResponse _ _ a‖ ^ 2) = _
  rw [integer_complex_response_mass]
  ring

/-- The printed nominal response, scaled by ten thousand before normalization. -/
noncomputable def fiveBitPrintedTernaryResponse : Fin 3 → ℂ :=
  normalizedIntegerResponse ![10000, 0, 0] ![0, -1065, 11064]

/-- A short exact response ratio for the same oracle with success exceeding 0.9547. -/
noncomputable def fiveBitTernaryWitness : Fin 3 → ℂ :=
  normalizedIntegerResponse ![-1, -9, 10] ![0, 0, 0]

/-- The exact decimals in the printed response give a normalized state. -/
theorem five_bit_printed_ternary_response_normalized : Normalized fiveBitPrintedTernaryResponse :=
  normalized_integer_response _ _ (by decide)

/-- The replacement response is a normalized state. -/
theorem five_bit_ternary_witness_normalized : Normalized fiveBitTernaryWitness :=
  normalized_integer_response _ _ (by decide)

/-- The computed integer shell masses of the printed decimal ratios. -/
private def fivePrintedShellMass (j : Fin 6) : ℤ :=
  ![81216591512, 4029759944, 2089314008, 4029759944, 2089314008, 55908731912] j

/-- The computed integer shell masses of the replacement ratios. -/
private def fiveWitnessShellMass (j : Fin 6) : ℤ :=
  ![25992, 5528, 4616, 5528, 4616, 8216] j

/-- The printed response's squared shell norms have the stated integer numerators. -/
private theorem five_printed_shell_sq (j : Fin 6) :
    permutationShellMagnitude fiveBitPrintedTernaryRule fiveBitPrintedTernaryResponse j ^ 2 =
      (fivePrintedShellMass j : ℝ) / 223546321 := by
  have h : ∀ j : Fin 6, integerResponseMass
      (permutationShellBlock fiveBitPrintedTernaryRule j *ᵥ ![10000, 0, 0])
      (permutationShellBlock fiveBitPrintedTernaryRule j *ᵥ ![0, -1065, 11064]) =
        fivePrintedShellMass j := by decide
  unfold fiveBitPrintedTernaryResponse
  rw [normalized_integer_shell_sq _ _ _ (by decide), h]
  have hm : integerResponseMass ![10000, 0, 0] ![0, -1065, 11064] = 223546321 := by decide
  rw [hm]
  norm_num

/-- The replacement response's squared shell norms have the stated integer numerators. -/
private theorem five_witness_shell_sq (j : Fin 6) :
    permutationShellMagnitude fiveBitPrintedTernaryRule fiveBitTernaryWitness j ^ 2 =
      (fiveWitnessShellMass j : ℝ) / 182 := by
  have h : ∀ j : Fin 6, integerResponseMass
      (permutationShellBlock fiveBitPrintedTernaryRule j *ᵥ ![-1, -9, 10])
      (permutationShellBlock fiveBitPrintedTernaryRule j *ᵥ ![0, 0, 0]) =
        fiveWitnessShellMass j := by decide
  unfold fiveBitTernaryWitness
  rw [normalized_integer_shell_sq _ _ _ (by decide), h]
  have hm : integerResponseMass ![-1, -9, 10] ![0, 0, 0] = 182 := by decide
  rw [hm]
  norm_num

/-- The five-bit word sum counts each shell with its exact multiplicity. -/
private theorem sum_five_shells {K : Type*} [AddCommMonoid K] (f : Fin 6 → K) :
    (∑ w : Word 5, f (hammingShell w)) = ∑ j : Fin 6, multiplicityFive j • f j := by
  rw [← Finset.sum_fiberwise' Finset.univ hammingShell f]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_const, five_shell_card]

/-- The fixed-response five-bit problem has the six-shell rational-root objective. -/
private theorem five_bit_walsh_score_eq (σ : Fin 6 → Equiv.Perm (Fin 3)) (ψ : Fin 3 → ℂ) :
    permutationWalshScore σ ψ =
      (∑ j : Fin 6, (multiplicityFive j : ℝ) * permutationShellMagnitude σ ψ j) ^ 2 / 32768 := by
  unfold permutationWalshScore
  rw [sum_five_shells (permutationShellMagnitude σ ψ)]
  simp only [nsmul_eq_mul, show ((2 : ℝ) ^ 5) ^ 3 = 32768 by norm_num]

/-- Lower and upper root bounds transfer by multiplication by the positive denominators. -/
private theorem integer_root_bounds (m d : ℕ) (hm : 0 < m) (hd : 0 < d)
    (v : ℤ) (l u : ℕ)
    (hl : (m : ℤ) * (l : ℤ) ^ 2 ≤ (d : ℤ) ^ 2 * v)
    (hu : (d : ℤ) ^ 2 * v ≤ (m : ℤ) * (u : ℤ) ^ 2)
    (x : ℝ) (hx : 0 ≤ x) (hsq : x ^ 2 = (v : ℝ) / (m : ℝ)) :
    (l / (d : ℝ)) ≤ x ∧ x ≤ u / (d : ℝ) := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd₂ : 0 < (d : ℝ) ^ 2 := pow_pos hd' 2
  have hlo := (Int.cast_le (R := ℝ)).mpr hl
  have hup := (Int.cast_le (R := ℝ)).mpr hu
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast] at hlo hup
  constructor
  · apply (sq_le_sq₀ (by positivity) hx).mp
    rw [hsq, div_pow]
    apply (div_le_div_iff₀ hd₂ hm').2
    simpa only [mul_comm] using hlo
  · apply (sq_le_sq₀ hx (by positivity)).mp
    rw [hsq, div_pow]
    apply (div_le_div_iff₀ hm' hd₂).2
    simpa only [mul_comm] using hup

/-- The lower root approximations at denominator one hundred million for the printed response. -/
private def fivePrintedRoot (j : Fin 6) : ℕ :=
  ![1906068991, 424576374, 305715947, 424576374, 305715947, 1581452155] j

/-- The lower root approximations at denominator one hundred thousand for the replacement. -/
private def fiveWitnessRoot (j : Fin 6) : ℕ := ![1195044, 551122, 503613, 551122, 503613, 671884] j

/-- Every root approximation for the printed response passes an exact integer square bracket. -/
private theorem five_printed_root_certificate :
    ∀ j : Fin 6, (223546321 : ℤ) * (fivePrintedRoot j : ℤ) ^ 2 ≤
      100000000 ^ 2 * fivePrintedShellMass j ∧
      100000000 ^ 2 * fivePrintedShellMass j ≤
        (223546321 : ℤ) * ((fivePrintedRoot j + 1 : ℕ) : ℤ) ^ 2 := by decide

/-- Every root approximation for the replacement passes an exact integer square bracket. -/
private theorem five_witness_root_certificate :
    ∀ j : Fin 6, (182 : ℤ) * (fiveWitnessRoot j : ℤ) ^ 2 ≤
      100000 ^ 2 * fiveWitnessShellMass j ∧
      100000 ^ 2 * fiveWitnessShellMass j ≤
        (182 : ℤ) * ((fiveWitnessRoot j + 1 : ℕ) : ℤ) ^ 2 := by decide

/-- Integer numerator sums give bounds on the whole real weighted shell sum. -/
private theorem five_root_sum_bracket (r : Fin 6 → ℕ) (d : ℕ) (x : Fin 6 → ℝ)
    (h : ∀ j, (r j / (d : ℝ)) ≤ x j ∧ x j ≤ ((r j + 1 : ℕ) : ℝ) / d) :
    ((∑ j, multiplicityFive j * r j : ℕ) : ℝ) / d ≤ ∑ j, (multiplicityFive j : ℝ) * x j ∧
      (∑ j, (multiplicityFive j : ℝ) * x j) ≤
        ((∑ j, multiplicityFive j * (r j + 1) : ℕ) : ℝ) / d := by
  push_cast
  simp only [Finset.sum_div]
  constructor
  · apply Finset.sum_le_sum
    intro j _
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h j).1 (Nat.cast_nonneg _)
  · apply Finset.sum_le_sum
    intro j _
    rw [mul_div_assoc]
    have hj := (h j).2
    simp only [Nat.cast_add, Nat.cast_one] at hj
    exact mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _)

/-- The nominal printed response has success in the strict interval (0.6365, 0.6366)
after optimizing the final unitary. -/
private theorem five_bit_printed_walsh_interval :
    6365 / 10000 < permutationWalshScore fiveBitPrintedTernaryRule fiveBitPrintedTernaryResponse ∧
      permutationWalshScore fiveBitPrintedTernaryRule fiveBitPrintedTernaryResponse < 6366 / 10000 := by
  have hb (j : Fin 6) : _ := five_printed_root_certificate j
  have hh := five_root_sum_bracket fivePrintedRoot 100000000
    (permutationShellMagnitude fiveBitPrintedTernaryRule fiveBitPrintedTernaryResponse)
    (fun j => integer_root_bounds 223546321 100000000 (by decide) (by decide)
      _ _ _ (hb j).1 (hb j).2 _ (norm_nonneg _) (five_printed_shell_sq j))
  have lo : (∑ j : Fin 6, multiplicityFive j * fivePrintedRoot j) = 14441905961 := by decide
  have hi : (∑ j : Fin 6, multiplicityFive j * (fivePrintedRoot j + 1)) = 14441905993 := by decide
  rw [lo, hi] at hh
  rw [five_bit_walsh_score_eq]
  constructor
  · refine lt_of_lt_of_le (show (6365 : ℝ) / 10000 <
      ((14441905961 : ℝ) / 100000000) ^ 2 / 32768 by norm_num) ?_
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh.1 2) (by norm_num)
  · refine lt_of_le_of_lt ?_ (show ((14441905993 : ℝ) / 100000000) ^ 2 / 32768 <
      6366 / 10000 by norm_num)
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ ?_ hh.2 2) (by norm_num)
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))

/-- The same oracle admits a replacement response above the competitor cutoff of 0.9547. -/
private theorem five_bit_witness_walsh_lower :
    9547 / 10000 < permutationWalshScore fiveBitPrintedTernaryRule fiveBitTernaryWitness := by
  have hb (j : Fin 6) : _ := five_witness_root_certificate j
  have hh := five_root_sum_bracket fiveWitnessRoot 100000
    (permutationShellMagnitude fiveBitPrintedTernaryRule fiveBitTernaryWitness)
    (fun j => integer_root_bounds 182 100000 (by decide) (by decide)
      _ _ _ (hb j).1 (hb j).2 _ (norm_nonneg _) (five_witness_shell_sq j))
  have lo : (∑ j : Fin 6, multiplicityFive j * fiveWitnessRoot j) = 17687953 := by decide
  rw [lo] at hh
  rw [five_bit_walsh_score_eq]
  refine lt_of_lt_of_le (show (9547 : ℝ) / 10000 <
    ((17687953 : ℝ) / 100000) ^ 2 / 32768 by norm_num) ?_
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh.1 2) (by norm_num)

/-- For the printed normalized decimal response, even the optimal final unitary has success
between 0.6365 and 0.6366. This refutes the §6 reported response for the five-bit example. -/
theorem five_bit_printed_ternary_readout_counterexample :
    (∀ U : Matrix (Word 5 × Fin 3) (Word 5 × Fin 3) ℂ, U ∈ Matrix.unitaryGroup _ _ →
      permutationReadoutSuccess fiveBitPrintedTernaryRule fiveBitPrintedTernaryResponse U <
        6366 / 10000) ∧
    (∃ U : Matrix (Word 5 × Fin 3) (Word 5 × Fin 3) ℂ, U ∈ Matrix.unitaryGroup _ _ ∧
      6365 / 10000 <
        permutationReadoutSuccess fiveBitPrintedTernaryRule fiveBitPrintedTernaryResponse U) := by
  have h := five_bit_permutation_readout_optimal fiveBitPrintedTernaryRule fiveBitPrintedTernaryResponse
  refine ⟨fun U hU => (h.1 U hU).trans_lt five_bit_printed_walsh_interval.2, ?_⟩
  obtain ⟨U, hU, he⟩ := h.2
  refine ⟨U, hU, ?_⟩
  rw [he]
  exact five_bit_printed_walsh_interval.1

/-- A concrete response for the same printed oracle has success above 0.9547 using the
paper's final unitary and data-label readout. -/
theorem five_bit_ternary_replacement_attains :
    ∃ U : Matrix (Word 5 × Fin 3) (Word 5 × Fin 3) ℂ, U ∈ Matrix.unitaryGroup _ _ ∧
      9547 / 10000 < permutationReadoutSuccess fiveBitPrintedTernaryRule fiveBitTernaryWitness U := by
  obtain ⟨U, hU, he⟩ := (five_bit_permutation_readout_optimal
    fiveBitPrintedTernaryRule fiveBitTernaryWitness).2
  refine ⟨U, hU, ?_⟩
  rw [he]
  exact five_bit_witness_walsh_lower


/-- The six-shell residual is the cleared quadratic form of the tangent inequality. -/
private theorem five_residual_form_real (t : Fin 6 → ℕ) (L : ℕ)
    (G : Fin 6 → Matrix (Fin 3) (Fin 3) ℤ) (ht : ∀ j, 0 < t j) (v : Fin 3 → ℝ) :
    quadraticThree ((weightedTernaryResidual multiplicityFive t L G).map (fun z => (z : ℝ))) v =
      ((∏ j, (t j : ℝ)) * 10000) *
        ((2 * (L / (10000 : ℝ)) -
          ∑ j, (multiplicityFive j : ℝ) * (t j / (10000 : ℝ))) * (∑ a, v a ^ 2) -
          ∑ j, (multiplicityFive j : ℝ) *
            quadraticThree ((G j).map (fun z => (z : ℝ))) v / (t j / (10000 : ℝ))) := by
  unfold quadraticThree
  simp_rw [Matrix.map_apply, weighted_ternary_residual_entry_real multiplicityFive t L G ht]
  simp only [Fin.sum_univ_three, Fin.sum_univ_six]
  norm_num; ring

/-- The six-shell cleared residual is symmetric. -/
private theorem five_ternary_residual_symm (t : Fin 6 → ℕ) (L : ℕ)
    (σ : Fin 6 → Equiv.Perm (Fin 3)) (a b : Fin 3) :
    weightedTernaryResidual multiplicityFive t L (ternaryShellGram σ) a b =
      weightedTernaryResidual multiplicityFive t L (ternaryShellGram σ) b a := by
  simp only [weightedTernaryResidual, Matrix.of_apply, eq_comm (a := a) (b := b),
    ternaryShellGram, Matrix.mul_apply, Matrix.transpose_apply]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

/-- Exact leading-minor conditions for the symmetric integer residual. -/
private def PositiveTernaryMinors (A : Matrix (Fin 3) (Fin 3) ℤ) : Prop :=
  0 < A 0 0 ∧ 0 < A 0 0 * A 1 1 - A 0 1 ^ 2 ∧
    0 ≤ symmetricThreeDet (A 0 0) (A 0 1) (A 0 2) (A 1 1) (A 1 2) (A 2 2)

/-- Integer leading minors give a real nonnegative quadratic form. -/
private theorem cast_residual_quadratic_nonneg (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hSymm : ∀ a b, A a b = A b a) (hMin : PositiveTernaryMinors A) (v : Fin 3 → ℝ) :
    0 ≤ quadraticThree (A.map (fun z => (z : ℝ))) v := by
  apply quadratic_three_of_minors
  · intro a b
    exact congrArg (fun z : ℤ => (z : ℝ)) (hSymm a b)
  · exact Int.cast_pos.mpr hMin.1
  · have h := (Int.cast_pos (R := ℝ)).mpr hMin.2.1
    simpa only [Matrix.map_apply, Int.cast_sub, Int.cast_mul, Int.cast_pow] using h
  · have h := Int.cast_nonneg (R := ℝ) hMin.2.2
    simpa only [Matrix.map_apply, symmetricThreeDet, Int.cast_add, Int.cast_sub,
      Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using h

/-- A checked six-shell integer certificate bounds the fixed-response score for a whole oracle. -/
private theorem five_ternary_upper_of_minors (σ : Fin 6 → Equiv.Perm (Fin 3))
    (t : Fin 6 → ℕ) (L : ℕ) (ht : ∀ j, 0 < t j)
    (hMin : PositiveTernaryMinors (weightedTernaryResidual multiplicityFive t L (ternaryShellGram σ)))
    (ψ : Fin 3 → ℂ) (hψ : Normalized ψ) :
    permutationWalshScore σ ψ ≤ (L / (10000 : ℝ)) ^ 2 / 32768 := by
  let q (j : Fin 6) := (t j : ℝ) / 10000
  let coeff := 2 * (L / (10000 : ℝ)) - ∑ j, (multiplicityFive j : ℝ) * q j
  let scale := (∏ j, (t j : ℝ)) * 10000
  have hscale : 0 < scale :=
    mul_pos (Finset.prod_pos (fun j _ => Nat.cast_pos.mpr (ht j))) (by norm_num)
  let Q (v : Fin 3 → ℝ) :=
    ∑ j, (multiplicityFive j : ℝ) *
      quadraticThree ((ternaryShellGram σ j).map (fun z => (z : ℝ))) v / q j
  have hquad (v : Fin 3 → ℝ) : 0 ≤ coeff * (∑ a, v a ^ 2) - Q v := by
    have h := cast_residual_quadratic_nonneg _ (five_ternary_residual_symm t L σ) hMin v
    rw [five_residual_form_real _ _ _ ht] at h
    exact nonneg_of_mul_nonneg_right h hscale
  let vr (a : Fin 3) := (ψ a).re
  let vi (a : Fin 3) := (ψ a).im
  have hsum : Q vr + Q vi =
      ∑ j, (multiplicityFive j : ℝ) * permutationShellMagnitude σ ψ j ^ 2 / q j := by
    unfold Q
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [permutation_shell_magnitude_sq]
    ring
  have htotal := add_nonneg (hquad vr) (hquad vi)
  have hmass : (∑ a, vr a ^ 2) + (∑ a, vi a ^ 2) = 1 :=
    normalized_real_imag_mass ψ hψ
  have hh : 0 ≤ coeff * ((∑ a, vr a ^ 2) + (∑ a, vi a ^ 2)) - (Q vr + Q vi) := by
    linarith only [htotal]
  rw [hmass, mul_one, hsum] at hh
  rw [five_bit_walsh_score_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply shell_sum_le_of_tangent multiplicityFive (by decide) _ q
    (fun j => div_pos (Nat.cast_pos.mpr (ht j)) (by norm_num))
  exact le_sub_iff_add_le'.mp (sub_nonneg.mp hh)

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryTangentBlock0 : Array (Fin 7776 × (Fin 6 → ℕ)) := #[
  (4827, ![120838, 54084, 50994, 54084, 50994, 70113]),
  (0, ![320000, 1, 1, 1, 1, 1]),
  (1, ![313475, 11547, 11547, 11547, 11547, 11547]),
  (3, ![310161, 14142, 14142, 14142, 14142, 14142]),
  (6, ![290517, 34641, 11547, 11547, 34641, 57735]),
  (7, ![285657, 46188, 23094, 1, 23094, 46188]),
  (8, ![283901, 39158, 18257, 14142, 33665, 55976]),
  (9, ![281425, 44721, 23094, 11547, 28284, 50332]),
  (18, ![274591, 42426, 14142, 14142, 42426, 70711]),
  (19, ![268825, 50332, 23094, 11547, 36515, 64291]),
  (21, ![266833, 56569, 28284, 1, 28284, 56569]),
  (22, ![264953, 50990, 24495, 14142, 37417, 64807]),
  (36, ![120000, 40000, 40000, 40000, 40000, 200000]),
  (37, ![267582, 34641, 11547, 11547, 34641, 127017]),
  (38, ![263818, 28284, 23094, 23094, 28284, 118884]),
  (39, ![262425, 33665, 18257, 18257, 33665, 124633]),
  (42, ![66639, 97999, 19600, 58800, 19600, 97999]),
  (43, ![261279, 69282, 1, 23094, 1, 69282]),
  (44, ![255473, 61644, 14142, 33665, 14142, 61644]),
  (45, ![255343, 67330, 11547, 28284, 11547, 67330]),
  (48, ![84421, 71677, 33185, 47256, 41736, 165925]),
  (49, ![239305, 54772, 14142, 18257, 42426, 125698]),
  (50, ![237206, 56569, 28284, 23094, 28284, 113137]),
  (51, ![234947, 57735, 23094, 20000, 36515, 120554]),
  (52, ![234947, 57735, 23094, 20000, 36515, 120554]),
  (53, ![92122, 73801, 30000, 46368, 45826, 160253]),
  (54, ![65858, 84930, 28293, 53091, 34040, 141465]),
  (55, ![235797, 69282, 11547, 23094, 34641, 100664]),
  (56, ![67738, 83701, 25216, 50626, 41479, 148968]),
  (57, ![232092, 73030, 23094, 23094, 23094, 92376]),
  (58, ![229928, 68799, 18257, 27080, 33665, 97639]),
  (59, ![231517, 66332, 23094, 30551, 28284, 90185])
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryTangentBlock1 : Array (Fin 7776 × (Fin 6 → ℕ)) := #[
  (108, ![241661, 28284, 28284, 28284, 28284, 141421]),
  (109, ![237206, 36515, 23094, 23094, 36515, 148773]),
  (111, ![237065, 42426, 14142, 14142, 42426, 155563]),
  (112, ![232809, 37417, 24495, 24495, 37417, 148997]),
  (114, ![224499, 56569, 23094, 36515, 28284, 115470]),
  (115, ![222711, 67330, 23094, 28284, 23094, 118884]),
  (116, ![94186, 88607, 28854, 50758, 35532, 117776]),
  (117, ![221811, 69282, 11547, 23094, 34641, 128582]),
  (118, ![217256, 66332, 23094, 30551, 28284, 120554]),
  (119, ![220454, 62716, 18257, 31623, 33665, 123018]),
  (126, ![226716, 70711, 14142, 42426, 14142, 70711]),
  (127, ![224202, 78316, 11547, 36515, 11547, 78316]),
  (129, ![226274, 84853, 1, 28284, 1, 84853]),
  (130, ![219545, 78740, 14142, 37417, 14142, 78740]),
  (132, ![203470, 61644, 24495, 37417, 37417, 122474]),
  (133, ![200666, 70238, 23094, 30551, 36515, 127017]),
  (135, ![200499, 73485, 14142, 24495, 42426, 134907]),
  (136, ![197990, 74833, 28284, 28284, 28284, 123288]),
  (217, ![267582, 11547, 11547, 34641, 34641, 103923]),
  (218, ![263818, 23094, 23094, 28284, 28284, 113137]),
  (219, ![262425, 18257, 18257, 33665, 33665, 107393]),
  (222, ![261534, 11547, 11547, 11547, 11547, 173205]),
  (223, ![261279, 23094, 1, 23094, 1, 161658]),
  (224, ![255473, 18257, 14142, 18257, 14142, 170685]),
  (225, ![255343, 23094, 11547, 23094, 11547, 164924]),
  (228, ![241661, 36515, 23094, 23094, 36515, 141421]),
  (229, ![239305, 33665, 14142, 33665, 42426, 130894]),
  (230, ![237206, 46188, 28284, 23094, 28284, 134660]),
  (231, ![234947, 41633, 23094, 30551, 36515, 131149]),
  (232, ![234947, 41633, 23094, 30551, 36515, 131149]),
  (233, ![235089, 39158, 24495, 27080, 37417, 138323]),
  (234, ![236784, 33665, 18257, 18257, 33665, 168325])
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryTangentBlock2 : Array (Fin 7776 × (Fin 6 → ℕ)) := #[
  (235, ![235797, 36515, 11547, 28284, 34641, 157480]),
  (236, ![231517, 41633, 23094, 20000, 28284, 163707]),
  (237, ![232092, 46188, 23094, 23094, 23094, 156631]),
  (238, ![229928, 39158, 18257, 27080, 33665, 159792]),
  (239, ![231517, 41633, 23094, 20000, 28284, 163707]),
  (252, ![265330, 1, 46188, 1, 46188, 1]),
  (253, ![100000, 20000, 60000, 20000, 100000, 20000]),
  (254, ![260000, 11547, 44721, 11547, 50332, 11547]),
  (255, ![261151, 14142, 39158, 14142, 55976, 14142]),
  (258, ![281188, 34641, 34641, 11547, 11547, 57735]),
  (260, ![276767, 39158, 33665, 14142, 18257, 55976]),
  (261, ![279046, 44721, 28284, 11547, 23094, 50332]),
  (264, ![243036, 34641, 44721, 11547, 50332, 57735]),
  (265, ![246171, 39158, 33665, 14142, 59442, 55976]),
  (266, ![240000, 46188, 46188, 1, 46188, 46188]),
  (267, ![240555, 44721, 40000, 11547, 54160, 50332]),
  (268, ![240555, 44721, 40000, 11547, 54160, 50332]),
  (269, ![237908, 39158, 43970, 14142, 52281, 55976]),
  (270, ![251794, 42426, 39158, 14142, 39158, 70711]),
  (271, ![256125, 50332, 28284, 11547, 46188, 64291]),
  (272, ![248193, 50332, 40000, 11547, 36515, 64291]),
  (273, ![251396, 56569, 36515, 1, 36515, 56569]),
  (274, ![249399, 50990, 33665, 14142, 43970, 64807]),
  (275, ![248193, 50332, 40000, 11547, 36515, 64291]),
  (288, ![61521, 34248, 58707, 34248, 58707, 171240]),
  (289, ![60394, 29532, 44779, 45250, 73801, 163194]),
  (290, ![59588, 42480, 46566, 32256, 72030, 178317]),
  (291, ![61480, 24581, 45480, 48299, 72448, 159195]),
  (292, ![66666, 43673, 44126, 31745, 73728, 178020]),
  (293, ![62483, 32560, 58376, 36212, 58801, 169460]),
  (294, ![221510, 28284, 28284, 23094, 23094, 182574]),
  (295, ![222711, 36515, 23094, 28284, 23094, 173590])
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryTangentBlock3 : Array (Fin 7776 × (Fin 6 → ℕ)) := #[
  (296, ![220454, 39158, 18257, 14142, 33665, 187439]),
  (297, ![218785, 40000, 20000, 23094, 30551, 180370]),
  (298, ![218785, 40000, 20000, 23094, 30551, 180370]),
  (299, ![215870, 33665, 27080, 24495, 27080, 182026]),
  (300, ![62348, 82162, 43617, 48533, 27191, 135956]),
  (301, ![75211, 83051, 29927, 51962, 43481, 129797]),
  (303, ![97492, 57582, 33536, 53550, 51226, 152558]),
  (304, ![218785, 63246, 20000, 36515, 30551, 111952]),
  (305, ![73265, 72833, 46096, 45826, 31386, 152758]),
  (306, ![208327, 50990, 27080, 31623, 27080, 158114]),
  (307, ![208806, 54160, 20000, 36515, 30551, 148773]),
  (308, ![208806, 61101, 20000, 23094, 30551, 161658]),
  (309, ![207846, 63246, 23094, 28284, 23094, 152315]),
  (310, ![205426, 58310, 18257, 31623, 33665, 155563]),
  (311, ![203961, 57735, 28284, 30551, 23094, 155349]),
  (312, ![58924, 85399, 43930, 51260, 42074, 89652]),
  (313, ![59659, 86809, 34389, 52967, 52530, 86507]),
  (314, ![54559, 103566, 31809, 36339, 47398, 106007]),
  (315, ![57529, 91399, 28926, 50102, 52769, 99643]),
  (316, ![56534, 102660, 39485, 34419, 39485, 106187]),
  (317, ![60423, 91402, 46102, 44151, 34766, 100934]),
  (318, ![59016, 57832, 54489, 42126, 56904, 136263]),
  (319, ![59688, 50950, 45399, 45518, 70181, 141071]),
  (320, ![55723, 59243, 42480, 29620, 73579, 166908]),
  (321, ![69404, 47464, 41203, 42654, 71072, 160911]),
  (322, ![64729, 69555, 45743, 26526, 65489, 156896]),
  (323, ![55230, 53216, 57459, 34306, 57459, 154590]),
  (324, ![62862, 32312, 61473, 32312, 61473, 161562]),
  (325, ![62090, 27485, 47274, 43206, 79405, 149084]),
  (326, ![65016, 22155, 66577, 32595, 68867, 130601]),
  (327, ![61217, 35631, 52894, 28874, 84628, 142057]),
  (328, ![64013, 21938, 52878, 42162, 80267, 133958])
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryTangentBlock4 : Array (Fin 7776 × (Fin 6 → ℕ)) := #[
  (329, ![218174, 30551, 41633, 20000, 52915, 121655]),
  (330, ![233238, 36515, 36515, 23094, 23094, 141421]),
  (332, ![230796, 43970, 31623, 18257, 31623, 145373]),
  (333, ![234947, 50332, 23094, 11547, 36515, 145602]),
  (334, ![230651, 46188, 30551, 23094, 30551, 138564]),
  (335, ![230796, 43970, 31623, 18257, 31623, 145373]),
  (336, ![119356, 58281, 48558, 40084, 48558, 140480]),
  (337, ![114869, 53058, 39499, 44575, 64075, 138309]),
  (338, ![123312, 56413, 53483, 29234, 53483, 140816]),
  (339, ![127123, 61323, 40488, 27370, 66704, 145966]),
  (340, ![120791, 57313, 44061, 39061, 62168, 131871]),
  (341, ![208006, 55976, 37417, 27080, 46904, 105515]),
  (342, ![65370, 81122, 38576, 50316, 28882, 144408]),
  (343, ![65340, 82107, 26070, 55857, 42017, 132661]),
  (344, ![83153, 71808, 47559, 44933, 31135, 148486]),
  (346, ![101908, 78517, 31483, 49638, 44031, 130175]),
  (347, ![227156, 67330, 30551, 28284, 20000, 93808]),
  (348, ![133748, 70728, 47927, 37439, 59142, 70880]),
  (349, ![208806, 54160, 30551, 28284, 44721, 129615]),
  (350, ![203961, 57735, 36515, 20000, 40000, 137113]),
  (351, ![207043, 59442, 27080, 18257, 48305, 139762]),
  (352, ![204613, 61101, 36515, 23094, 36515, 128582]),
  (353, ![128106, 75645, 55913, 28783, 52930, 61826]),
  (354, ![144243, 59344, 50826, 36021, 47488, 117905]),
  (355, ![138742, 63789, 37836, 41967, 60992, 110804]),
  (356, ![111260, 54399, 57297, 41534, 50095, 112237]),
  (357, ![212603, 61101, 30551, 23094, 50332, 105830]),
  (358, ![117732, 58314, 44560, 46599, 63055, 100435]),
  (359, ![210396, 61101, 40000, 23094, 40000, 100664]),
  (649, ![237206, 23094, 23094, 36515, 36515, 134660]),
  (651, ![237065, 14142, 14142, 42426, 42426, 127279]),
  (652, ![232809, 24495, 24495, 37417, 37417, 134907])
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryTangentBlock5 : Array (Fin 7776 × (Fin 6 → ℕ)) := #[
  (654, ![224499, 28284, 23094, 23094, 28284, 182574]),
  (656, ![220454, 27080, 18257, 31623, 33665, 176446]),
  (657, ![221811, 28284, 11547, 36515, 34641, 168918]),
  (658, ![217256, 34641, 23094, 30551, 28284, 174738]),
  (659, ![220454, 27080, 18257, 31623, 33665, 176446]),
  (666, ![226716, 14142, 14142, 14142, 14142, 212132]),
  (667, ![224202, 23094, 11547, 23094, 11547, 205264]),
  (669, ![226274, 28284, 1, 28284, 1, 197990]),
  (670, ![219545, 24495, 14142, 24495, 14142, 205426]),
  (672, ![203470, 37417, 24495, 24495, 37417, 187083]),
  (673, ![200666, 41633, 23094, 30551, 36515, 179258]),
  (675, ![200499, 37417, 14142, 37417, 42426, 173781]),
  (676, ![197990, 48990, 28284, 28284, 28284, 176635]),
  (685, ![222711, 28284, 36515, 23094, 56569, 118884]),
  (686, ![72933, 32949, 63032, 27737, 64547, 152963]),
  (687, ![62369, 29172, 48725, 40965, 79041, 149986]),
  (688, ![216487, 27080, 39158, 27080, 55976, 116333]),
  (689, ![65177, 28770, 46829, 43947, 74381, 158454]),
  (690, ![66000, 74982, 45056, 46248, 30683, 153415]),
  (692, ![64632, 72133, 43250, 48539, 33449, 156036]),
  (693, ![64636, 73726, 27349, 55445, 48213, 145603]),
  (694, ![230651, 54160, 30551, 28284, 30551, 111952]),
  (695, ![109659, 74234, 31931, 49585, 44267, 135060]),
  (696, ![62113, 49101, 69802, 30805, 69802, 62549]),
  (697, ![78192, 61503, 51899, 27107, 86491, 75405]),
  (698, ![67136, 55091, 66924, 24068, 66924, 98702]),
  (699, ![70192, 49236, 52628, 37618, 86705, 76914]),
  (700, ![75945, 62858, 58503, 19667, 76840, 96234]),
  (701, ![71778, 44207, 60953, 37679, 79553, 66962]),
  (702, ![228181, 33665, 33665, 18257, 18257, 168325]),
  (703, ![231517, 44721, 23094, 11547, 28284, 167730]),
  (704, ![227156, 40000, 30551, 23094, 20000, 161658])
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryTangentBlock6 : Array (Fin 7776 × (Fin 6 → ℕ)) := #[
  (706, ![225536, 43970, 27080, 18257, 27080, 165932]),
  (707, ![227156, 40000, 30551, 23094, 20000, 161658]),
  (708, ![104456, 72499, 58549, 39120, 45850, 71509]),
  (709, ![208806, 56569, 30551, 23094, 44721, 134660]),
  (710, ![101803, 77402, 55449, 34745, 41365, 103482]),
  (711, ![119490, 79939, 41155, 40887, 61119, 61955]),
  (713, ![114443, 71828, 49283, 43018, 57771, 63446]),
  (714, ![210713, 30551, 41633, 20000, 41633, 152753]),
  (715, ![212760, 37417, 31623, 18257, 50990, 154272]),
  (716, ![208006, 31623, 37417, 27080, 46904, 147648]),
  (717, ![212603, 36515, 30551, 28284, 50332, 143295]),
  (718, ![207846, 41633, 36515, 20000, 46188, 150111]),
  (719, ![210396, 40000, 40000, 23094, 40000, 144222]),
  (756, ![233238, 1, 56569, 1, 56569, 1]),
  (757, ![232952, 11547, 50332, 11547, 64291, 11547]),
  (759, ![237065, 14142, 42426, 14142, 70711, 14142]),
  (760, ![228473, 14142, 50990, 14142, 64807, 14142]),
  (762, ![237487, 34641, 50332, 11547, 44721, 57735]),
  (764, ![237908, 39158, 43970, 14142, 52281, 55976]),
  (765, ![243311, 44721, 36515, 11547, 56569, 50332]),
  (766, ![234947, 44721, 46188, 11547, 48990, 50332]),
  (767, ![237908, 39158, 43970, 14142, 52281, 55976]),
  (774, ![259615, 42426, 42426, 14142, 14142, 70711]),
  (775, ![261279, 50332, 36515, 11547, 23094, 64291]),
  (778, ![257294, 50990, 37417, 14142, 24495, 64807]),
  (780, ![217715, 42426, 50990, 14142, 50990, 70711]),
  (781, ![219697, 50332, 46188, 11547, 54160, 64291]),
  (783, ![224054, 50990, 37417, 14142, 61644, 64807]),
  (784, ![217256, 56569, 48990, 1, 48990, 56569]),
  (792, ![185472, 28284, 48990, 28284, 48990, 141421]),
  (793, ![61424, 26576, 52064, 43781, 67427, 161523]),
  (795, ![184932, 24495, 37417, 37417, 61644, 134907])
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryTangentBlock7 : Array (Fin 7776 × (Fin 6 → ℕ)) := #[
  (796, ![184932, 37417, 37417, 24495, 61644, 148997]),
  (798, ![58768, 62617, 54992, 43427, 51042, 131207]),
  (800, ![58037, 58595, 49373, 51220, 56973, 122566]),
  (801, ![59054, 54720, 40868, 51400, 70413, 126610]),
  (802, ![60999, 70459, 44247, 35264, 65509, 142781]),
  (803, ![59782, 74514, 33371, 48781, 64798, 123039]),
  (810, ![193391, 37417, 37417, 24495, 24495, 187083]),
  (811, ![195619, 46188, 30551, 23094, 30551, 184752]),
  (814, ![195448, 50990, 24495, 14142, 37417, 190263]),
  (816, ![193391, 61644, 37417, 37417, 24495, 122474]),
  (817, ![69025, 71997, 40463, 52726, 39524, 140477]),
  (819, ![195448, 64807, 24495, 42426, 37417, 110454]),
  (1297, ![285657, 23094, 23094, 23094, 23094, 69282]),
  (1298, ![283901, 33665, 18257, 18257, 33665, 61644]),
  (1299, ![281425, 28284, 23094, 23094, 28284, 67330]),
  (1302, ![270308, 1, 23094, 1, 69282, 1]),
  (1304, ![263818, 11547, 28284, 11547, 67330, 11547]),
  (1305, ![262425, 14142, 33665, 14142, 61644, 14142]),
  (1308, ![260896, 42426, 18257, 14142, 54772, 70711]),
  (1309, ![155809, 42340, 47165, 32778, 72408, 99781]),
  (1311, ![252719, 44721, 30551, 20000, 44721, 72111]),
  (1312, ![252719, 44721, 30551, 20000, 44721, 72111]),
  (1313, ![254165, 43970, 24495, 18257, 52281, 71647]),
  (1314, ![249800, 34641, 23094, 11547, 69282, 57735]),
  (1315, ![131695, 34941, 53201, 28734, 85060, 78843]),
  (1316, ![244131, 41633, 30551, 11547, 64291, 52915]),
  (1318, ![241247, 37417, 33665, 18257, 61644, 59442]),
  (1319, ![244131, 41633, 30551, 11547, 64291, 52915]),
  (1333, ![261279, 1, 1, 1, 1, 184752]),
  (1334, ![255473, 14142, 14142, 14142, 14142, 176446]),
  (1335, ![255343, 11547, 11547, 11547, 11547, 182209]),
  (1338, ![265330, 23094, 1, 23094, 46188, 115470])
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryTangentBlock8 : Array (Fin 7776 × (Fin 6 → ℕ)) := #[
  (1340, ![260000, 28284, 11547, 23094, 44721, 118884]),
  (1341, ![261151, 33665, 14142, 18257, 39158, 124633]),
  (1344, ![235372, 33665, 14142, 18257, 39158, 168325]),
  (1345, ![235797, 34641, 11547, 11547, 34641, 179258]),
  (1347, ![230651, 41633, 20000, 11547, 30551, 174738]),
  (1348, ![230651, 41633, 20000, 11547, 30551, 174738]),
  (1349, ![229347, 37417, 18257, 18257, 37417, 170685]),
  (1350, ![237487, 36515, 11547, 23094, 50332, 141421]),
  (1351, ![239305, 42426, 14142, 14142, 42426, 152096]),
  (1352, ![232952, 44721, 20000, 20000, 44721, 141892]),
  (1354, ![232809, 43970, 18257, 18257, 43970, 148997]),
  (1355, ![232952, 44721, 20000, 20000, 44721, 141892]),
  (1369, ![237206, 28284, 28284, 28284, 28284, 148773]),
  (1371, ![234947, 36515, 23094, 23094, 36515, 152315]),
  (1372, ![234947, 36515, 23094, 23094, 36515, 152315]),
  (1373, ![235089, 37417, 24495, 24495, 37417, 145373]),
  (1374, ![224499, 23094, 28284, 23094, 67330, 115470]),
  (1376, ![222711, 34641, 23094, 11547, 69282, 127017]),
  (1377, ![59825, 36700, 49877, 28800, 86646, 146209]),
  (1378, ![219545, 33665, 31623, 18257, 62716, 124633]),
  (1379, ![218174, 28284, 30551, 23094, 66332, 118884]),
  (1380, ![67715, 85209, 17094, 53224, 48377, 136237]),
  (1381, ![231517, 56569, 23094, 36515, 28284, 100664]),
  (1383, ![230651, 64291, 20000, 30551, 30551, 102632]),
  (1384, ![230651, 64291, 20000, 30551, 30551, 102632]),
  (1385, ![229347, 61644, 18257, 33665, 37417, 95568]),
  (1386, ![215407, 50332, 23094, 30551, 61101, 100000]),
  (1387, ![212760, 50990, 31623, 31623, 50990, 105515]),
  (1388, ![215097, 60000, 20000, 20000, 60000, 110151]),
  (1390, ![210238, 55976, 27080, 27080, 55976, 110454]),
  (1391, ![210396, 56569, 28284, 28284, 56569, 100664]),
  (1392, ![145131, 66087, 26363, 40113, 61998, 131301])
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryTangentBlock9 : Array (Fin 7776 × (Fin 6 → ℕ)) := #[
  (1393, ![212760, 50990, 31623, 31623, 50990, 105515]),
  (1394, ![215097, 60000, 20000, 20000, 60000, 110151]),
  (1395, ![210238, 55976, 27080, 27080, 55976, 110454]),
  (1397, ![210396, 56569, 28284, 28284, 56569, 100664]),
  (1398, ![213073, 48305, 24495, 27080, 52281, 135401]),
  (1399, ![140067, 68975, 39155, 40328, 66917, 70776]),
  (1400, ![211187, 54772, 18257, 18257, 54772, 145373]),
  (1401, ![207846, 54160, 28284, 23094, 46188, 143295]),
  (1402, ![136177, 75557, 45322, 35274, 61792, 56896]),
  (1405, ![222711, 23094, 23094, 23094, 23094, 191833]),
  (1406, ![220454, 33665, 18257, 18257, 33665, 189209]),
  (1407, ![221811, 34641, 11547, 11547, 34641, 196299]),
  (1408, ![217256, 28284, 23094, 23094, 28284, 191137]),
  (1409, ![220454, 33665, 18257, 18257, 33665, 189209]),
  (1410, ![221510, 28284, 23094, 28284, 56569, 141421]),
  (1412, ![218174, 36515, 20000, 23094, 57735, 148773]),
  (1413, ![221058, 42426, 18257, 14142, 54772, 155563]),
  (1414, ![216487, 37417, 27080, 24495, 50990, 148997]),
  (1415, ![218174, 36515, 20000, 23094, 57735, 148773]),
  (1416, ![209921, 50990, 18257, 31623, 37417, 158114]),
  (1417, ![208806, 50332, 20000, 30551, 30551, 167730]),
  (1419, ![209444, 60000, 11547, 20000, 34641, 170880]),
  (1420, ![204613, 56569, 23094, 28284, 28284, 164924]),
  (1421, ![206398, 55976, 14142, 27080, 39158, 164722]),
  (1422, ![220000, 56569, 11547, 36515, 44721, 115470]),
  (1423, ![81778, 85265, 28662, 53346, 34601, 129237]),
  (1424, ![218174, 64291, 11547, 30551, 41633, 121655]),
  (1426, ![214942, 61644, 18257, 33665, 37417, 124633]),
  (1427, ![218174, 64291, 11547, 30551, 41633, 121655]),
  (1428, ![76347, 65426, 35613, 44412, 71713, 130567]),
  (1429, ![65021, 65390, 43681, 43496, 65758, 131049]),
  (1430, ![193907, 54160, 23094, 23094, 54160, 157480])
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryTangentBlock10 : Array (Fin 7776 × (Fin 6 → ℕ)) := #[
  (1431, ![195448, 54772, 18257, 18257, 54772, 165932]),
  (1433, ![193907, 54160, 23094, 23094, 54160, 157480]),
  (1434, ![63629, 86551, 26904, 51933, 61828, 87028]),
  (1435, ![59657, 86842, 34507, 52711, 52711, 86889]),
  (1436, ![66534, 92518, 17321, 45364, 66430, 97633]),
  (1437, ![60000, 103923, 20000, 34641, 60000, 103923]),
  (1438, ![61120, 94683, 35476, 45820, 45820, 98807]),
  (1513, ![261279, 46188, 1, 46188, 1, 46188]),
  (1514, ![71626, 92497, 17104, 64457, 17104, 92497]),
  (1515, ![255343, 50332, 11547, 44721, 11547, 50332]),
  (1520, ![260000, 23094, 11547, 28284, 44721, 113137]),
  (1521, ![261151, 18257, 14142, 33665, 39158, 107393]),
  (1525, ![235797, 50332, 11547, 44721, 34641, 82462]),
  (1527, ![141906, 66346, 18916, 58399, 42976, 115485]),
  (1528, ![64265, 79246, 26787, 58393, 40918, 131247]),
  (1529, ![229347, 59442, 18257, 37417, 37417, 88318]),
  (1530, ![237487, 46188, 11547, 28284, 50332, 115470]),
  (1531, ![69631, 57439, 17321, 65494, 51962, 147175]),
  (1532, ![232952, 50332, 20000, 30551, 44721, 110151]),
  (1534, ![232809, 43970, 18257, 37417, 43970, 107393]),
  (1535, ![78783, 79448, 30067, 51922, 45694, 134885]),
  (1550, ![276767, 33665, 33665, 18257, 18257, 61644]),
  (1551, ![279046, 28284, 28284, 23094, 23094, 67330]),
  (1554, ![307246, 1, 23094, 1, 23094, 1]),
  (1556, ![303754, 11547, 23094, 11547, 23094, 11547]),
  (1557, ![306920, 14142, 18257, 14142, 18257, 14142]),
  (1560, ![263439, 42426, 33665, 14142, 33665, 70711]),
  (1561, ![268825, 36515, 23094, 23094, 36515, 78316]),
  (1563, ![263059, 44721, 30551, 20000, 30551, 72111]),
  (1564, ![263059, 44721, 30551, 20000, 30551, 72111]),
  (1565, ![259358, 43970, 33665, 18257, 33665, 71647]),
  (1566, ![277609, 34641, 28284, 11547, 36515, 57735])
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryTangentBlock11 : Array (Fin 7776 × (Fin 6 → ℕ)) := #[
  (1568, ![274955, 41633, 30551, 11547, 30551, 52915]),
  (1570, ![277248, 37417, 24495, 18257, 33665, 59442]),
  (1571, ![274955, 41633, 30551, 11547, 30551, 52915]),
  (1585, ![81830, 63164, 32562, 63164, 32562, 141260]),
  (1587, ![77596, 70333, 32918, 68090, 20460, 111146]),
  (1588, ![218785, 52915, 20000, 41633, 30551, 120554]),
  (1589, ![64276, 82250, 42420, 54585, 20343, 120766]),
  (1590, ![233238, 28284, 23094, 28284, 46188, 141421]),
  (1592, ![232952, 36515, 11547, 23094, 50332, 148773]),
  (1593, ![232809, 31623, 18257, 31623, 43970, 142127]),
  (1594, ![232809, 31623, 18257, 31623, 43970, 142127]),
  (1595, ![228619, 30551, 23094, 30551, 46188, 141892]),
  (1596, ![222261, 70711, 18257, 42426, 18257, 70711]),
  (1597, ![224202, 64291, 11547, 50332, 11547, 64291]),
  (1599, ![221811, 72111, 11547, 44721, 11547, 72111]),
  (1600, ![221811, 72111, 11547, 44721, 11547, 72111]),
  (1601, ![217409, 71647, 18257, 43970, 18257, 71647]),
  (1602, ![216949, 56569, 20000, 36515, 41633, 115470]),
  (1603, ![220454, 52281, 18257, 43970, 33665, 108628]),
  (1606, ![216487, 58310, 14142, 39158, 39158, 116333]),
  (1607, ![84536, 69987, 32372, 50169, 51519, 147795]),
  (1608, ![109255, 86151, 32123, 50817, 31146, 111180]),
  (1609, ![220454, 52281, 18257, 43970, 33665, 108628]),
  (1611, ![216487, 58310, 14142, 39158, 39158, 116333]),
  (1613, ![213542, 61101, 23094, 36515, 36515, 113137]),
  (1614, ![70283, 75498, 45908, 45826, 29614, 150000]),
  (1615, ![200666, 54160, 23094, 46188, 36515, 118884]),
  (1616, ![198158, 65828, 18257, 33665, 43970, 130894]),
  (1617, ![78867, 61006, 36300, 62874, 35222, 136601]),
  (1618, ![197990, 63246, 23094, 40000, 36515, 123288]),
  (1621, ![82304, 59955, 34641, 59955, 34641, 153973]),
  (1622, ![90453, 74304, 48597, 46440, 25265, 135050])
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryTangentBlock12 : Array (Fin 7776 × (Fin 6 → ℕ)) := #[
  (1623, ![99740, 73622, 31959, 46885, 43473, 153966]),
  (1624, ![93139, 59963, 35585, 59933, 33697, 146586]),
  (1625, ![78218, 75502, 30027, 45820, 45808, 165156]),
  (1626, ![257682, 23094, 28284, 23094, 36515, 115470]),
  (1628, ![256125, 30551, 23094, 20000, 40000, 121655]),
  (1630, ![257294, 27080, 24495, 27080, 33665, 116333]),
  (1631, ![256125, 30551, 23094, 20000, 40000, 121655]),
  (1632, ![67475, 78644, 42801, 48397, 26148, 147519]),
  (1633, ![66000, 67654, 32645, 61881, 29633, 147711]),
  (1636, ![76537, 63158, 32790, 60936, 33993, 151445]),
  (1637, ![224944, 62716, 27080, 31623, 31623, 98995]),
  (1638, ![76950, 96025, 23035, 57615, 23035, 96025]),
  (1640, ![89080, 96220, 27025, 52877, 27025, 96220]),
  (1642, ![249399, 59442, 18257, 37417, 18257, 59442]),
  (1643, ![249533, 64291, 20000, 30551, 20000, 64291]),
  (1644, ![228910, 46188, 30551, 28284, 41633, 115470]),
  (1645, ![235089, 43970, 24495, 33665, 37417, 114601]),
  (1646, ![228619, 54160, 28284, 23094, 40000, 118884]),
  (1647, ![232809, 52281, 18257, 24495, 43970, 124633]),
  (1649, ![228619, 54160, 28284, 23094, 40000, 118884]),
  (1650, ![134733, 78953, 29811, 47510, 37869, 120208]),
  (1651, ![71670, 84076, 23151, 55718, 38744, 134196]),
  (1652, ![224944, 62716, 27080, 31623, 31623, 98995]),
  (1654, ![226274, 61101, 28284, 36515, 23094, 92376]),
  (1731, ![81986, 59274, 34228, 60646, 35067, 153193]),
  (1732, ![79740, 61174, 16559, 62926, 52949, 144823]),
  (1736, ![222711, 11547, 23094, 34641, 69282, 103923]),
  (1737, ![61721, 29145, 46933, 41904, 79340, 152584]),
  (1738, ![219545, 18257, 31623, 33665, 62716, 107393]),
  (1739, ![218174, 23094, 30551, 28284, 66332, 113137]),
  (1741, ![231517, 23094, 23094, 28284, 28284, 169706]),
  (1743, ![230651, 30551, 20000, 30551, 30551, 162891])
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryTangentBlock13 : Array (Fin 7776 × (Fin 6 → ℕ)) := #[
  (1744, ![230651, 30551, 20000, 30551, 30551, 162891]),
  (1745, ![229347, 33665, 18257, 24495, 37417, 166733]),
  (1746, ![80962, 47014, 36450, 32166, 103599, 86586]),
  (1747, ![75038, 42354, 51845, 44610, 86393, 60843]),
  (1748, ![75195, 33525, 34136, 45309, 102409, 80661]),
  (1750, ![98270, 35734, 42835, 45371, 93671, 59613]),
  (1751, ![97252, 54753, 45053, 26758, 94987, 73362]),
  (1752, ![215407, 30551, 23094, 20000, 61101, 152753]),
  (1753, ![212760, 27080, 31623, 27080, 50990, 152096]),
  (1754, ![215097, 30551, 20000, 30551, 60000, 141892]),
  (1755, ![210238, 27080, 27080, 31623, 55976, 146742]),
  (1757, ![210396, 36515, 28284, 23094, 56569, 148773]),
  (1759, ![122937, 57389, 41958, 55211, 57001, 80534]),
  (1760, ![211187, 43970, 18257, 37417, 54772, 125698]),
  (1761, ![126933, 65142, 44480, 47766, 56324, 81293]),
  (1762, ![136020, 54124, 32765, 54817, 70529, 59966]),
  (1766, ![220454, 18257, 18257, 33665, 33665, 178326]),
  (1767, ![218785, 20000, 20000, 30551, 30551, 185831]),
  (1768, ![124264, 34640, 34640, 52914, 52914, 164196]),
  (1769, ![126787, 43711, 43711, 43465, 43465, 171254]),
  (1772, ![232952, 23094, 11547, 36515, 50332, 134660]),
  (1775, ![228619, 30551, 23094, 30551, 46188, 141892]),
  (1776, ![222261, 14142, 18257, 14142, 18257, 212132]),
  (1777, ![224202, 11547, 11547, 11547, 11547, 219393]),
  (1779, ![221811, 20000, 11547, 20000, 11547, 212603]),
  (1780, ![221811, 20000, 11547, 20000, 11547, 212603]),
  (1781, ![217409, 18257, 18257, 18257, 18257, 212446]),
  (1782, ![216949, 28284, 20000, 23094, 41633, 182574]),
  (1784, ![218174, 30551, 11547, 30551, 41633, 175499]),
  (1786, ![216487, 31623, 14142, 27080, 39158, 183121]),
  (1787, ![213542, 36515, 23094, 23094, 36515, 181108]),
  (1788, ![216949, 28284, 20000, 23094, 41633, 182574])
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryTangentBlock14 : Array (Fin 7776 × (Fin 6 → ℕ)) := #[
  (1790, ![218174, 30551, 11547, 30551, 41633, 175499]),
  (1791, ![216487, 31623, 14142, 27080, 39158, 183121]),
  (1793, ![213542, 36515, 23094, 23094, 36515, 181108]),
  (1794, ![198494, 37417, 27080, 24495, 39158, 187083]),
  (1795, ![200666, 36515, 23094, 23094, 36515, 195278]),
  (1796, ![198158, 33665, 18257, 33665, 43970, 182026]),
  (1797, ![197990, 40000, 23094, 28284, 36515, 187617]),
  (1798, ![197990, 40000, 23094, 28284, 36515, 187617]),
  (1801, ![130679, 32530, 63207, 32530, 63207, 97590]),
  (1803, ![131786, 31251, 61606, 33409, 65490, 97926]),
  (1804, ![240555, 28284, 40000, 23094, 54160, 67330]),
  (1805, ![237908, 33665, 43970, 18257, 52281, 61644]),
  (1806, ![233238, 1, 46188, 1, 73030, 1]),
  (1808, ![237206, 11547, 36515, 11547, 78316, 11547]),
  (1809, ![232809, 14142, 43970, 14142, 71647, 14142]),
  (1811, ![228619, 11547, 46188, 11547, 73030, 11547]),
  (1813, ![261279, 36515, 36515, 23094, 23094, 78316]),
  (1817, ![259358, 43970, 33665, 18257, 33665, 71647]),
  (1818, ![238886, 34641, 40000, 11547, 61101, 57735]),
  (1819, ![237908, 33665, 43970, 18257, 52281, 61644]),
  (1822, ![238467, 37417, 37417, 18257, 59442, 59442]),
  (1823, ![235797, 41633, 41633, 11547, 57735, 52915]),
  (1824, ![238886, 34641, 40000, 11547, 61101, 57735]),
  (1825, ![237908, 33665, 43970, 18257, 52281, 61644]),
  (1827, ![238467, 37417, 37417, 18257, 59442, 59442]),
  (1829, ![235797, 41633, 41633, 11547, 57735, 52915]),
  (1830, ![222261, 42426, 43970, 14142, 59442, 70711]),
  (1831, ![219697, 36515, 46188, 23094, 54160, 78316]),
  (1832, ![226421, 43970, 33665, 18257, 65828, 71647]),
  (1833, ![140000, 34641, 60000, 34641, 60000, 103923]),
  (1834, ![221811, 44721, 41633, 20000, 57735, 72111]),
  (1837, ![210396, 23094, 40000, 23094, 40000, 161658])
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryTangentBlock15 : Array (Fin 7776 × (Fin 6 → ℕ)) := #[
  (1839, ![212603, 30551, 30551, 20000, 50332, 162891]),
  (1840, ![207846, 23094, 36515, 28284, 46188, 156631]),
  (1841, ![208006, 33665, 37417, 18257, 46904, 158535]),
  (1842, ![215407, 23094, 40000, 23094, 61101, 115470]),
  (1844, ![218174, 23094, 30551, 28284, 66332, 113137]),
  (1846, ![214942, 27080, 37417, 27080, 59442, 116333]),
  (1847, ![213542, 30551, 36515, 20000, 63246, 121655]),
  (1848, ![226716, 33665, 31623, 18257, 27080, 168325]),
  (1849, ![227156, 30551, 30551, 20000, 20000, 175499]),
  (1852, ![226274, 36515, 28284, 23094, 23094, 168918]),
  (1853, ![224944, 39158, 27080, 14142, 31623, 172627]),
  (1854, ![155742, 63775, 30164, 38438, 53925, 139268]),
  (1858, ![228473, 48305, 27080, 31623, 39158, 116333]),
  (1860, ![92397, 49791, 55723, 29430, 87373, 59878]),
  (1861, ![78511, 55640, 62350, 26535, 79449, 57274]),
  (1863, ![116062, 64765, 44109, 17252, 90811, 65513]),
  (1865, ![108630, 67704, 52348, 9427, 79564, 87954]),
  (1866, ![126358, 71482, 42833, 37829, 69883, 61727]),
  (1867, ![119949, 71480, 52051, 34976, 59152, 75129]),
  (1868, ![206398, 48305, 27080, 31623, 50990, 133417]),
  (1870, ![118431, 74187, 48009, 31342, 53536, 116848]),
  (1873, ![72686, 39579, 68554, 39579, 68554, 55899]),
  (1875, ![75682, 35577, 59711, 45749, 77764, 59366]),
  (1876, ![85732, 52913, 52913, 34640, 87174, 55296]),
  (1878, ![62580, 31990, 61330, 31990, 63144, 159950]),
  (1880, ![58488, 27111, 48358, 43043, 79823, 146745]),
  (1881, ![63081, 20864, 55120, 42055, 78828, 130790]),
  (1883, ![213542, 30551, 36515, 20000, 63246, 121655]),
  (1884, ![226716, 33665, 31623, 18257, 27080, 168325]),
  (1885, ![161138, 52908, 52908, 34636, 34636, 128263]),
  (1887, ![226274, 36515, 28284, 23094, 23094, 168918]),
  (1889, ![224944, 39158, 27080, 14142, 31623, 172627])
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryTangentBlock16 : Array (Fin 7776 × (Fin 6 → ℕ)) := #[
  (1890, ![205913, 30551, 36515, 20000, 54160, 152753]),
  (1894, ![210238, 39158, 27080, 14142, 55976, 159792]),
  (1895, ![205589, 41633, 34641, 11547, 52915, 155349]),
  (1896, ![76513, 75948, 46977, 45269, 27675, 145994]),
  (1899, ![95041, 78997, 33427, 51716, 41821, 124502]),
  (1902, ![107671, 72769, 59796, 39476, 38620, 74390]),
  (1903, ![110450, 63070, 59253, 45981, 43969, 66288]),
  (1904, ![121584, 73534, 41167, 48139, 58351, 58618]),
  (1905, ![115474, 65587, 48444, 51292, 53887, 57107]),
  (1909, ![58007, 52626, 52881, 52626, 52881, 124686]),
  (1910, ![59166, 46202, 38184, 58292, 71261, 119482]),
  (1911, ![58159, 44788, 45671, 59992, 61263, 115639]),
  (1912, ![62046, 60400, 33919, 53680, 71521, 120052]),
  (1914, ![61978, 34052, 58057, 34052, 60782, 170258]),
  (1916, ![185113, 23094, 30551, 36515, 70238, 134660]),
  (1917, ![66342, 19705, 48245, 49855, 69488, 154217]),
  (1918, ![184932, 31623, 33665, 31623, 65828, 142127]),
  (1919, ![185113, 36515, 30551, 23094, 70238, 148773]),
  (1921, ![195619, 30551, 30551, 30551, 30551, 190088]),
  (1925, ![198158, 43970, 18257, 18257, 43970, 192700]),
  (1926, ![192527, 44721, 28284, 30551, 54160, 152753]),
  (1927, ![60145, 52110, 38919, 48865, 72684, 140592]),
  (1928, ![193907, 46188, 23094, 36515, 54160, 144222]),
  (1930, ![61290, 46361, 29677, 55069, 80382, 128286]),
  (1932, ![59042, 69650, 46999, 45253, 54759, 130761]),
  (1933, ![59979, 73018, 49226, 38806, 52911, 137312]),
  (1934, ![60210, 71503, 34730, 46411, 69383, 124658]),
  (1935, ![73829, 80232, 30000, 49988, 52434, 130495]),
  (1939, ![76048, 68821, 45197, 52805, 26113, 145652]),
  (1940, ![198158, 59442, 18257, 43970, 43970, 114601]),
  (1947, ![221811, 44721, 11547, 50332, 34641, 102632]),
  (1948, ![81151, 67486, 32783, 62441, 29696, 137465])
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryTangentBlock17 : Array (Fin 7776 × (Fin 6 → ℕ)) := #[
  (1952, ![218174, 23094, 20000, 36515, 57735, 134660]),
  (1953, ![221058, 14142, 18257, 42426, 54772, 127279]),
  (1954, ![60098, 29640, 44984, 45276, 73500, 163246]),
  (1955, ![218174, 23094, 20000, 36515, 57735, 134660]),
  (1957, ![59434, 69380, 30437, 69380, 48981, 73510]),
  (1959, ![60000, 69282, 20000, 69282, 60000, 69282]),
  (1960, ![58965, 78968, 35670, 61782, 45592, 80355]),
  (1961, ![66269, 77461, 17321, 61520, 65058, 77443]),
  (1962, ![220000, 28284, 11547, 23094, 44721, 182574]),
  (1966, ![214942, 24495, 18257, 33665, 37417, 177576]),
  (1968, ![56377, 61892, 26356, 43192, 85741, 133076]),
  (1971, ![61511, 42930, 26966, 59720, 80899, 117223]),
  (1975, ![208806, 41633, 20000, 41633, 30551, 155349]),
  (1976, ![206398, 48305, 14142, 39158, 39158, 152096]),
  (1977, ![209444, 44721, 11547, 44721, 34641, 145602]),
  (1978, ![204613, 48990, 23094, 40000, 28284, 152315]),
  (1982, ![230796, 31623, 31623, 31623, 31623, 138323]),
  (1983, ![234947, 23094, 23094, 36515, 36515, 138564]),
  (1984, ![230651, 30551, 30551, 30551, 30551, 145602]),
  (1985, ![230796, 31623, 31623, 31623, 31623, 138323]),
  (1988, ![256125, 20000, 23094, 30551, 40000, 110151]),
  (1991, ![256125, 20000, 23094, 30551, 40000, 110151]),
  (1993, ![231517, 28284, 23094, 23094, 28284, 173590]),
  (1997, ![224944, 31623, 27080, 27080, 31623, 164722]),
  (1998, ![249800, 11547, 23094, 11547, 23094, 173205]),
  (2000, ![249533, 20000, 20000, 20000, 20000, 167730]),
  (2002, ![249399, 18257, 18257, 18257, 18257, 173781]),
  (2003, ![249533, 20000, 20000, 20000, 20000, 167730]),
  (2004, ![228910, 36515, 30551, 23094, 41633, 141421]),
  (2006, ![228619, 40000, 28284, 28284, 40000, 134660]),
  (2007, ![232809, 33665, 18257, 33665, 43970, 134907]),
  (2009, ![228619, 40000, 28284, 28284, 40000, 134660])
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryTangentBlock18 : Array (Fin 7776 × (Fin 6 → ℕ)) := #[
  (2011, ![231517, 28284, 23094, 23094, 28284, 173590]),
  (2012, ![224944, 31623, 27080, 27080, 31623, 164722]),
  (2017, ![150882, 45387, 48778, 45387, 48778, 114221]),
  (2019, ![158243, 46872, 38078, 46872, 59490, 110499]),
  (2020, ![122267, 45774, 47230, 51032, 54216, 118019]),
  (2021, ![139447, 54962, 46154, 42687, 56480, 111251]),
  (2024, ![218174, 28284, 30551, 23094, 66332, 118884]),
  (2027, ![213542, 20000, 36515, 30551, 63246, 110151]),
  (2029, ![121929, 63106, 32930, 58166, 30772, 134943]),
  (2033, ![151225, 70387, 26700, 52640, 40570, 108127]),
  (2034, ![228910, 36515, 30551, 23094, 41633, 141421]),
  (2038, ![228473, 39158, 27080, 27080, 39158, 142127]),
  (2040, ![131464, 65774, 41535, 39669, 59451, 113252]),
  (2041, ![120681, 52910, 45650, 44520, 59915, 123410]),
  (2043, ![210238, 48305, 27080, 39158, 55976, 90554]),
  (2045, ![140137, 64568, 42801, 38944, 60368, 101045]),
  (2047, ![121592, 61413, 52629, 46309, 49720, 85172]),
  (2048, ![125711, 76428, 42201, 38226, 59771, 84302]),
  (2055, ![243311, 28284, 36515, 23094, 56569, 67330]),
  (2056, ![234947, 28284, 46188, 23094, 48990, 67330]),
  (2058, ![255082, 1, 46188, 1, 56569, 1]),
  (2060, ![256125, 11547, 40000, 11547, 61101, 11547]),
  (2062, ![254689, 14142, 43970, 14142, 54772, 14142]),
  (2063, ![256125, 11547, 40000, 11547, 61101, 11547]),
  (2064, ![245085, 42426, 43970, 14142, 37417, 70711]),
  (2065, ![140145, 34564, 59863, 34719, 60134, 104001]),
  (2068, ![140000, 34641, 60000, 34641, 60000, 103923]),
  (2069, ![246171, 43970, 37417, 18257, 43970, 71647]),
  (2070, ![272764, 34641, 36515, 11547, 28284, 57735]),
  (2074, ![272397, 37417, 33665, 18257, 24495, 59442]),
  (2076, ![233238, 34641, 46188, 11547, 56569, 57735]),
  (2079, ![241247, 37417, 33665, 18257, 61644, 59442])
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryTangentBlock19 : Array (Fin 7776 × (Fin 6 → ℕ)) := #[
  (2083, ![248193, 36515, 40000, 23094, 36515, 78316]),
  (2084, ![246171, 43970, 37417, 18257, 43970, 71647]),
  (2086, ![244677, 44721, 41633, 20000, 34641, 72111]),
  (2091, ![58616, 50930, 43792, 55061, 63434, 127990]),
  (2092, ![60992, 68196, 39605, 39467, 68437, 144034]),
  (2094, ![61824, 34196, 58535, 34196, 59229, 170979]),
  (2096, ![59121, 28304, 45791, 45115, 73672, 162603]),
  (2099, ![213542, 30551, 28284, 30551, 54160, 141892]),
  (2100, ![130000, 86603, 30000, 51962, 30000, 86603]),
  (2101, ![203961, 46188, 28284, 36515, 23094, 161658]),
  (2105, ![128190, 81643, 30000, 54803, 30853, 94054]),
  (2106, ![210713, 28284, 30551, 23094, 34641, 182574]),
  (2110, ![214942, 37417, 18257, 18257, 37417, 188503]),
  (2112, ![111905, 76652, 40340, 46667, 31413, 132342]),
  (2115, ![75255, 85519, 29537, 55615, 36628, 117504]),
  (2118, ![59376, 84940, 49164, 50993, 29646, 90737]),
  (2119, ![58378, 77192, 45351, 59704, 35478, 81812]),
  (2120, ![60526, 88293, 29846, 55607, 49585, 87387]),
  (2125, ![135832, 49354, 45279, 49354, 45279, 129074]),
  (2127, ![118596, 46497, 37082, 52306, 61093, 133243]),
  (2128, ![140586, 54917, 48064, 45841, 50568, 103225]),
  (2132, ![61432, 27926, 48114, 42658, 77104, 153804]),
  (2135, ![218174, 28284, 30551, 23094, 66332, 118884]),
  (2137, ![128360, 51642, 43581, 54253, 60532, 76430]),
  (2141, ![140288, 61759, 36644, 43252, 75772, 52981]),
  (2142, ![228910, 36515, 30551, 23094, 41633, 141421]),
  (2146, ![228473, 39158, 27080, 27080, 39158, 142127]),
  (2148, ![128631, 61216, 46494, 37157, 58140, 121624]),
  (2150, ![141148, 60108, 42117, 39350, 64334, 102445]),
  (2151, ![149517, 58652, 33081, 43944, 65602, 105223]),
  (2155, ![65271, 76749, 42382, 50614, 27746, 145801]),
  (2156, ![120242, 76010, 30610, 50367, 42722, 123248])
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryTangentBlock20 : Array (Fin 7776 × (Fin 6 → ℕ)) := #[
  (3891, ![266833, 28284, 28284, 28284, 28284, 84853]),
  (3892, ![264953, 37417, 24495, 24495, 37417, 78740]),
  (3896, ![244131, 30551, 30551, 20000, 64291, 64291]),
  (3899, ![244131, 30551, 30551, 20000, 64291, 64291]),
  (3906, ![241661, 1, 28284, 1, 84853, 1]),
  (3910, ![232809, 14142, 37417, 14142, 78740, 14142]),
  (3912, ![231084, 42426, 24495, 14142, 73485, 70711]),
  (3915, ![224054, 37417, 37417, 24495, 61644, 78740]),
  (3927, ![232092, 23094, 23094, 23094, 23094, 180370]),
  (3928, ![229928, 33665, 18257, 18257, 33665, 177576]),
  (3932, ![232952, 44721, 20000, 30551, 44721, 121655]),
  (3935, ![86288, 75737, 30758, 45622, 44293, 161836]),
  (3937, ![215097, 34641, 20000, 11547, 60000, 163707]),
  (3941, ![210396, 28284, 28284, 23094, 56569, 157480]),
  (3942, ![221510, 23094, 23094, 23094, 73030, 115470]),
  (3946, ![216487, 33665, 27080, 18257, 68799, 124633]),
  (3948, ![209921, 48305, 18257, 27080, 59442, 135401]),
  (3951, ![129350, 66127, 43302, 43862, 65010, 68437]),
  (3955, ![101816, 59995, 34638, 19998, 103914, 63629]),
  (3956, ![101442, 45594, 45594, 35572, 94806, 57731]),
  (3999, ![226274, 1, 1, 1, 1, 226274]),
  (4000, ![219545, 14142, 14142, 14142, 14142, 219545]),
  (4004, ![218174, 30551, 11547, 20000, 41633, 190088]),
  (4007, ![218174, 30551, 11547, 20000, 41633, 190088]),
  (4014, ![233238, 28284, 1, 28284, 56569, 141421]),
  (4018, ![228473, 37417, 14142, 24495, 50990, 148997]),
  (4020, ![198494, 37417, 14142, 24495, 50990, 187083]),
  (4023, ![200499, 42426, 14142, 14142, 42426, 200499]),
  (4035, ![197990, 28284, 28284, 28284, 28284, 197990]),
  (4040, ![193907, 46188, 23094, 28284, 54160, 161658]),
  (4043, ![60547, 62287, 35356, 45801, 74786, 133767]),
  (4050, ![185472, 28284, 28284, 28284, 74833, 141421])
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryTangentBlock21 : Array (Fin 7776 × (Fin 6 → ℕ)) := #[
  (4054, ![184932, 42426, 24495, 14142, 73485, 155563]),
  (4056, ![198494, 61644, 14142, 37417, 50990, 122474]),
  (4059, ![195448, 61644, 24495, 37417, 37417, 134907]),
  (4107, ![64302, 64264, 31540, 64264, 31540, 146271]),
  (4108, ![229928, 52281, 18257, 43970, 33665, 86795]),
  (4112, ![232952, 30551, 20000, 30551, 44721, 141892]),
  (4115, ![232952, 30551, 20000, 30551, 44721, 141892]),
  (4117, ![164506, 49420, 22255, 49420, 66766, 107053]),
  (4121, ![132745, 52872, 35951, 48979, 60183, 125607]),
  (4126, ![216487, 18257, 27080, 33665, 68799, 107393]),
  (4131, ![137140, 59784, 35002, 50575, 68128, 68446]),
  (4135, ![215097, 41633, 20000, 41633, 60000, 90185]),
  (4136, ![210396, 46188, 28284, 36515, 56569, 100664]),
  (4143, ![140000, 34641, 60000, 34641, 60000, 103923]),
  (4144, ![249399, 37417, 33665, 24495, 43970, 78740]),
  (4148, ![274955, 30551, 30551, 20000, 30551, 64291]),
  (4151, ![274955, 30551, 30551, 20000, 30551, 64291]),
  (4157, ![137740, 33267, 59981, 34621, 62326, 102509]),
  (4158, ![257682, 1, 36515, 1, 67330, 1]),
  (4162, ![257294, 14142, 33665, 14142, 65828, 14142]),
  (4164, ![247790, 42426, 33665, 14142, 52281, 70711]),
  (4172, ![235797, 30551, 41633, 20000, 57735, 64291]),
  (4179, ![58499, 68416, 39500, 68416, 39500, 73237]),
  (4180, ![55768, 79335, 26420, 62498, 55695, 79188]),
  (4187, ![213542, 23094, 23094, 28284, 36515, 184752]),
  (4189, ![104475, 73611, 18703, 65941, 35792, 104910]),
  (4193, ![106415, 73936, 33890, 58700, 26821, 119181]),
  (4194, ![215407, 28284, 23094, 28284, 61101, 141421]),
  (4198, ![71708, 19405, 28949, 50140, 87181, 154440]),
  (4200, ![130000, 86603, 30000, 51962, 30000, 86603]),
  (4203, ![205426, 46904, 18257, 37417, 33665, 161864]),
  (4207, ![59816, 48421, 36422, 63084, 62947, 119271])
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryTangentBlock22 : Array (Fin 7776 × (Fin 6 → ℕ)) := #[
  (4216, ![167326, 43218, 43218, 43938, 43938, 132010]),
  (4220, ![249533, 11547, 20000, 11547, 20000, 179258]),
  (4223, ![249533, 11547, 20000, 11547, 20000, 179258]),
  (4229, ![228619, 36515, 28284, 23094, 40000, 148773]),
  (4230, ![255082, 23094, 23094, 23094, 46188, 115470]),
  (4234, ![254689, 27080, 18257, 27080, 43970, 116333]),
  (4236, ![223756, 33665, 27080, 18257, 39158, 168325]),
  (4244, ![228619, 36515, 28284, 23094, 40000, 148773]),
  (4265, ![148887, 62617, 46000, 41739, 49305, 99457]),
  (4266, ![212289, 23094, 36515, 23094, 67330, 115470]),
  (4272, ![149578, 76950, 28704, 45368, 44205, 108754]),
  (4275, ![225536, 55976, 27080, 39158, 27080, 97639]),
  (4280, ![205589, 50332, 34641, 30551, 52915, 110151]),
  (4287, ![207846, 40000, 23094, 40000, 23094, 164924]),
  (4292, ![213542, 23094, 23094, 28284, 36515, 184752]),
  (4297, ![72967, 58223, 24453, 54828, 77423, 118802]),
  (4306, ![214942, 31623, 18257, 31623, 59442, 142127]),
  (4308, ![84595, 84836, 10697, 50940, 68678, 92638]),
  (4315, ![218174, 50332, 11547, 44721, 41633, 110151]),
  (4316, ![213542, 54160, 23094, 40000, 36515, 118884]),
  (4539, ![226274, 56569, 1, 56569, 1, 56569]),
  (4540, ![219545, 64807, 14142, 50990, 14142, 64807]),
  (4558, ![228473, 24495, 14142, 37417, 50990, 134907]),
  (4563, ![200499, 50990, 14142, 50990, 42426, 110454]),
  (4580, ![71377, 89900, 22792, 64048, 22792, 89900]),
  (4583, ![249533, 52915, 20000, 41633, 20000, 52915]),
  (4589, ![92784, 60676, 35856, 59236, 33443, 147802]),
  (4604, ![138668, 56789, 26826, 54832, 49280, 132824]),
  (4648, ![257294, 37417, 37417, 24495, 24495, 78740]),
  (4662, ![300666, 1, 28284, 1, 28284, 1]),
  (4666, ![300333, 14142, 24495, 14142, 24495, 14142]),
  (4668, ![255734, 42426, 37417, 14142, 37417, 70711])
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryTangentBlock23 : Array (Fin 7776 × (Fin 6 → ℕ)) := #[
  (4683, ![197990, 48990, 28284, 48990, 28284, 123288]),
  (4698, ![224499, 28284, 28284, 28284, 48990, 141421]),
  (4704, ![213073, 70711, 24495, 42426, 24495, 70711]),
  (4774, ![184932, 14142, 24495, 42426, 73485, 127279]),
  (4779, ![195448, 24495, 24495, 37417, 37417, 184932]),
  (4805, ![98753, 29951, 51876, 48237, 83549, 55511]),
  (4820, ![205589, 20000, 34641, 30551, 52915, 150997]),
  (4884, ![213073, 14142, 24495, 14142, 24495, 212132]),
  (4899, ![217256, 28284, 48990, 28284, 48990, 84853]),
  (4914, ![224499, 1, 48990, 1, 74833, 1])
]

/-- The blocks of the five-bit finite certificate. -/
private def fiveTernaryTangentBlocks : Array (Array (Fin 7776 × (Fin 6 → ℕ))) := #[
  fiveTernaryTangentBlock0, fiveTernaryTangentBlock1, fiveTernaryTangentBlock2, fiveTernaryTangentBlock3,
  fiveTernaryTangentBlock4, fiveTernaryTangentBlock5, fiveTernaryTangentBlock6, fiveTernaryTangentBlock7,
  fiveTernaryTangentBlock8, fiveTernaryTangentBlock9, fiveTernaryTangentBlock10, fiveTernaryTangentBlock11,
  fiveTernaryTangentBlock12, fiveTernaryTangentBlock13, fiveTernaryTangentBlock14, fiveTernaryTangentBlock15,
  fiveTernaryTangentBlock16, fiveTernaryTangentBlock17, fiveTernaryTangentBlock18, fiveTernaryTangentBlock19,
  fiveTernaryTangentBlock20, fiveTernaryTangentBlock21, fiveTernaryTangentBlock22, fiveTernaryTangentBlock23
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryOrbitBlock0 : Array (ℕ) := #[
  12, 8976, 8982, 26892, 26894, 8980, 53760, 62724, 71688, 80652, 80654, 71690,
  53766, 71698, 62730, 80658, 80662, 71694, 161232, 170196, 170202, 188112, 197076, 170204,
  161234, 170198, 170206, 197078, 188114, 170200, 53764, 71696, 71692, 80660, 80656, 62728,
  322416, 331380, 340344, 349308, 349310, 340346, 376176, 385140, 394104, 403068, 403070, 394106,
  429936, 438900, 447864, 456828, 465792, 474756, 483720, 492684, 501648, 510612, 519576, 528540,
  483722, 492686, 528542, 519578, 510614, 501650, 429938, 438902, 474758, 465794, 456830, 447866,
  322422, 340354, 331386, 349314, 349318, 340350, 429946, 447874, 438910, 465802, 456838, 474766,
  376182, 394114, 385146, 403074, 403078, 394110, 483726, 528546, 492690, 510618, 519582, 501654,
  483730, 501658, 492694, 519586, 510622, 528550, 429942, 474762, 438906, 456834, 465798, 447870,
  967200, 976164, 976170, 994080, 1003044, 976172, 1020960, 1029924, 1038888, 1047852, 1056816, 1065780,
  1020966, 1065786, 1029930, 1047858, 1056822, 1038894, 1128456, 1137420, 1137426, 1155336, 1164300, 1137428,
  1182216, 1191180, 1191186, 1209096, 1218060, 1191188, 1020968, 1038896, 1065788, 1047860, 1056824, 1029932,
  967202, 976166, 976174, 1003046, 994082, 976168, 1020962, 1029926, 1065782, 1056818, 1047854, 1038890,
  1020970, 1038898, 1029934, 1056826, 1047862, 1065790, 1182218, 1191182, 1191190, 1218062, 1209098, 1191184,
  1128458, 1137422, 1137430, 1164302, 1155337, 1137424, 1020964, 1065784, 1038892, 1056820, 1047856, 1029928,
  322420, 340352, 340348, 349316, 349312, 331384, 429944, 447872, 474764, 456836, 465800, 438908,
  429940, 474760, 447868, 465796, 456832, 438904, 483728, 501656, 528548, 510620, 519584, 492692,
  483724, 528544, 501652, 519580, 510616, 492688, 376180, 394112, 394108, 403076, 403072, 385144,
  322417, 1943184, 1952148, 1961112, 1961114, 1952150, 1987980, 1996944, 2005908, 2014872, 2014874, 2005910,
  2041740, 2050704, 2059668, 2068632, 2077596, 2086560, 2095524, 2104488, 2113452, 2122416, 2131380, 2140344,
  2095526, 2104490, 2140346, 2131382, 2122418, 2113454, 2041742, 2050706, 2086562, 2077598, 2068634, 2059670,
  2256732, 2265696, 2274660, 2283624, 2283626, 2274662, 2310492, 62725, 2328408, 2337372, 2337374, 2328410,
  2364240, 2373204, 2382168, 2391132, 2400096, 2409060, 2418024, 2426988, 2435952, 2444916, 2453880, 2462844,
  2418026, 2426990, 2462846, 2453882, 2444918, 2435954, 2364242, 2373206, 2409062, 2400098, 2391134, 2382170,
  2579232, 2588196, 2597160, 2606124, 2615088, 2624052, 2633016, 2641980, 2650944, 2659908, 2668872, 2677836,
  2686800, 2695764, 1029931, 2713680, 2722644, 2731608, 2740572, 2749536, 2758500, 2767464, 2776428, 2785392,
  2794356, 2803320, 2812284, 2821248, 2830212, 2839176, 2848140, 2857104, 2866068, 2875032, 2883996, 2892960,
  2901924, 2910888, 2919852, 2928816, 2937780, 2946744, 2955708, 2059677, 2973624, 2982588, 2991552, 3000516,
  3009480, 3018444, 3027408, 3036372, 3045336, 3054300, 3063264, 3072228, 3081192, 510617, 3099108, 3108072,
  3117036, 3126000, 3134964, 3143928, 3152892, 3161856, 3170820, 3179784, 3188748, 3197712, 3206676, 3215640,
  2901926, 2910890, 2946746, 2937782, 2928818, 2919854, 2955710, 2059679, 3000518, 2991554, 2982590, 2973626,
  3170822, 3179786, 3215642, 3206678, 3197714, 3188750, 3117038, 3126002, 3161858, 3152894, 3143930, 3134966,
  3063266, 3072230, 3108074, 3099110, 510619, 3081194, 3009482, 3018446, 3054302, 3045338, 3036374, 3027410,
  2579234, 2588198, 2624054, 2615090, 2606126, 2597162, 2633018, 2641982, 2677838, 2668874, 2659910, 2650946,
  2848142, 2857106, 2892962, 2883998, 2875034, 2866070, 2794358, 2803322, 2839178, 2830214, 2821250, 2812286,
  2740574, 2749538, 2785394, 2776430, 2767465, 2758502, 2686802, 2695766, 2731610, 2722646, 2713682, 1029929
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryOrbitBlock1 : Array (ℕ) := #[
  322423, 1952158, 1943190, 1961118, 1961122, 1952154, 2041750, 2059678, 2050714, 2077606, 2068642, 2086570,
  1987986, 2005918, 1996950, 2014878, 2014882, 2005914, 2095530, 2140350, 2104494, 2122422, 2131386, 2113458,
  2095534, 2113462, 2104498, 2131390, 2122426, 2140354, 2041746, 2086566, 2050710, 2068638, 2077602, 2059674,
  2579233, 2597170, 2588206, 2615098, 2606134, 2624062, 2686810, 1029927, 2695774, 2722654, 2713690, 2731618,
  2633026, 2650954, 2641990, 2668882, 2659918, 2677846, 2794366, 2812294, 2803330, 2830221, 2821258, 2839186,
  2740582, 2758510, 2749546, 2776438, 2767471, 2785402, 2848150, 2866078, 2857114, 2884006, 2875042, 2892970,
  2256738, 2274670, 2265702, 2283630, 2283634, 2274666, 2364250, 2382178, 2373214, 2400106, 2391142, 2409070,
  2310498, 2328418, 62731, 2337378, 2337382, 2328414, 2418030, 2462850, 2426994, 2444919, 2453886, 2435958,
  2418034, 2435962, 2426998, 2453890, 2444925, 2462854, 2364246, 2409066, 2373210, 2391138, 2400102, 2382174,
  2901930, 2946750, 2910894, 2928822, 2937786, 2919858, 3170826, 3215645, 3179790, 3197718, 3206682, 3188754,
  2955714, 3000522, 2059669, 2982594, 2991558, 2973630, 3063270, 3108078, 3072234, 510615, 3099114, 3081198,
  3117042, 3161862, 3126006, 3143934, 3152898, 3134970, 3009486, 3054306, 3018450, 3036378, 3045342, 3027414,
  2901934, 2919862, 2910898, 2937790, 2928826, 2946754, 3009490, 3027418, 3018454, 3045346, 3036382, 3054310,
  2955718, 2973634, 2059673, 2991562, 2982598, 3000526, 3117046, 3134974, 3126010, 3152902, 3143938, 3161866,
  3063274, 3081202, 3072238, 3099118, 510621, 3108082, 3170830, 3188758, 3179794, 3206686, 3197722, 3215641,
  2579237, 2624058, 2588202, 2606130, 2615094, 2597166, 2848146, 2892966, 2857110, 2875038, 2884002, 2866074,
  2633022, 2677842, 2641986, 2659914, 2668878, 2650950, 2740578, 2785398, 2749542, 2767470, 2776434, 2758506,
  2794362, 2839182, 2803326, 2821254, 2830215, 2812290, 2686806, 2731614, 2695770, 2713686, 2722650, 1029933,
  967201, 5811732, 5811738, 5829648, 5838612, 5811740, 5856528, 2641983, 5874444, 5883408, 5892372, 5901336,
  5856534, 5901342, 2641991, 5883414, 5892378, 5874450, 5964012, 5972976, 5972982, 5990892, 5999856, 5972984,
  6017772, 6026736, 6026742, 6044652, 6053616, 6026744, 5856536, 5874452, 5901344, 5883416, 5892380, 2641985,
  2901925, 6134196, 6143160, 6152124, 6161088, 6170052, 6179016, 447873, 6196932, 6205896, 6214860, 6223824,
  6232788, 6241752, 6250716, 6259680, 6268644, 6277608, 6286572, 6295536, 6304500, 2122421, 6322416, 6331380,
  6340344, 6349308, 6358272, 6367236, 3152903, 6385152, 6394116, 6403080, 6412044, 6421008, 6429972, 6438936,
  2901931, 6170058, 6134202, 6152130, 6161094, 6143166, 6394122, 6438941, 6403086, 6421014, 6429978, 6412050,
  6179022, 6223830, 447865, 6205902, 6214866, 6196938, 6286578, 6331386, 6295542, 2122419, 6322422, 6304506,
  6340350, 6385158, 6349314, 6367242, 3152897, 6358278, 6232794, 6277614, 6241758, 6259686, 6268650, 6250722,
  6770172, 6779136, 6779142, 6797052, 6806016, 6779144, 6823932, 2382177, 6841848, 6850812, 6859776, 6868740,
  6823938, 6868746, 2382169, 6850818, 6859782, 6841854, 6931416, 6940380, 6940386, 188115, 6967248, 6940388,
  6985164, 6994128, 6994134, 7012044, 7021008, 6994136, 6823940, 6841856, 6868748, 6850820, 6859784, 2382175,
  7092636, 7101600, 7101606, 7119516, 7128480, 7101608, 7146396, 2892967, 7164312, 7173276, 7182240, 7191204,
  7146402, 7191210, 2892969, 7173282, 7182246, 7164318, 7253880, 7262844, 7262850, 6053617, 7289712, 7262852,
  7307628, 7316592, 7316598, 7334508, 1218063, 7316600, 7146404, 7164320, 7191212, 7173284, 7182248, 2892961,
  2901933, 6143168, 6170060, 6152132, 6161096, 6134204, 6232796, 6250724, 6277616, 6259688, 6268652, 6241760,
  6394124, 6412052, 6438939, 6421016, 6429980, 6403088, 6286580, 6304508, 6331388, 2122427, 6322424, 6295544,
  6340352, 6358280, 6385160, 6367244, 3152895, 6349316, 6179024, 6196940, 6223832, 6205904, 6214868, 447871
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryOrbitBlock2 : Array (ℕ) := #[
  967203, 5811734, 5811742, 5838614, 5829650, 5811736, 5856530, 2641981, 5901338, 5892374, 5883410, 5874446,
  5856538, 5874454, 2641987, 5892382, 5883418, 5901346, 6017774, 6026738, 6026746, 6053618, 6044654, 6026740,
  5964014, 5972978, 5972986, 5999858, 5990893, 5972980, 5856532, 5901340, 5874448, 5892376, 5883412, 2641989,
  2901927, 6134198, 6170054, 6161090, 6152126, 6143162, 6179018, 447875, 6223826, 6214862, 6205898, 6196934,
  6394118, 6403082, 6438938, 6429974, 6421010, 6412046, 6340346, 6349310, 6385154, 3152901, 6367238, 6358274,
  6286574, 6295538, 6331382, 6322418, 2122423, 6304502, 6232790, 6241754, 6277610, 6268646, 6259682, 6250718,
  2901935, 6143170, 6134206, 6161098, 6152134, 6170062, 6232798, 6250726, 6241762, 6268654, 6259690, 6277618,
  6179026, 6196942, 447869, 6214870, 6205906, 6223834, 6340354, 6358282, 6349318, 3152893, 6367246, 6385162,
  6286582, 6304510, 6295546, 6322426, 2122425, 6331390, 6394126, 6412054, 6403090, 6429982, 6421018, 6438937,
  7092637, 7101602, 7101610, 7128482, 7119518, 7101604, 7146398, 2892965, 7191206, 7182242, 7173278, 7164314,
  7146406, 7164322, 2892963, 7182250, 7173286, 7191214, 7307630, 7316594, 7316602, 1218061, 7334510, 7316596,
  7253882, 7262846, 7262854, 7289714, 6053619, 7262848, 7146400, 7191208, 7164316, 7182244, 7173280, 2892971,
  6770174, 6779138, 6779146, 6806018, 6797054, 6779140, 6823934, 2382179, 6868742, 6859778, 6850814, 6841850,
  6823942, 6841858, 2382173, 6859786, 6850822, 6868750, 6985166, 6994130, 6994138, 7021009, 7012046, 6994132,
  6931418, 6940382, 6940390, 6967250, 188113, 6940384, 6823936, 6868744, 6841852, 6859780, 6850816, 2382171,
  2901929, 6170056, 6143164, 6161092, 6152128, 6134200, 6394120, 6438940, 6412048, 6429976, 6421012, 6403084,
  6232792, 6277612, 6250720, 6268648, 6259684, 6241756, 6340348, 6385156, 6358276, 3152899, 6367240, 6349312,
  6286576, 6331384, 6304504, 6322420, 2122417, 6295540, 6179020, 6223828, 6196936, 6214864, 6205900, 447867,
  322421, 1952156, 1952152, 1961120, 1961116, 1943188, 2041748, 2059676, 2086568, 2068640, 2077604, 2050712,
  2041744, 2086564, 2059672, 2077600, 2068636, 2050708, 2095532, 2113460, 2140352, 2122424, 2131388, 2104496,
  2095528, 2140348, 2113456, 2131384, 2122420, 2104492, 1987984, 2005916, 2005912, 2014880, 2014876, 1996948,
  2579235, 2597168, 2624060, 2606132, 2615096, 2588204, 2686808, 1029925, 2731616, 2713688, 2722652, 2695772,
  2848148, 2866076, 2892968, 2875040, 2884004, 2857112, 2740580, 2758508, 2785400, 2767469, 2776436, 2749544,
  2794364, 2812292, 2839184, 2821256, 2830220, 2803328, 2633024, 2650952, 2677844, 2659916, 2668880, 2641988,
  2579236, 2624056, 2597164, 2615092, 2606128, 2588200, 2848144, 2892964, 2866072, 2884000, 2875036, 2857108,
  2686804, 2731612, 1029935, 2722648, 2713684, 2695768, 2794360, 2839180, 2812288, 2830213, 2821252, 2803324,
  2740576, 2785396, 2758504, 2776432, 2767468, 2749540, 2633020, 2677840, 2650948, 2668876, 2659912, 2641984,
  2901932, 2919860, 2946752, 2928824, 2937788, 2910896, 3009488, 3027416, 3054308, 3036380, 3045344, 3018452,
  3170828, 3188756, 3215643, 3197720, 3206684, 3179792, 3063272, 3081200, 3108080, 510623, 3099116, 3072236,
  3117044, 3134972, 3161864, 3143936, 3152900, 3126008, 2955716, 2973632, 3000524, 2982596, 2991560, 2059675,
  2901928, 2946748, 2919856, 2937784, 2928820, 2910892, 3170824, 3215644, 3188752, 3206680, 3197716, 3179788,
  3009484, 3054304, 3027412, 3045340, 3036376, 3018448, 3117040, 3161860, 3134968, 3152896, 3143932, 3126004,
  3063268, 3108076, 3081196, 3099112, 510613, 3072232, 2955712, 3000520, 2973628, 2991556, 2982592, 2059671,
  2256736, 2274668, 2274664, 2283632, 2283628, 2265700, 2364248, 2382176, 2409068, 2391140, 2400104, 2373212,
  2364244, 2409064, 2382172, 2400100, 2391136, 2373208, 2418032, 2435960, 2462852, 2444924, 2453888, 2426996,
  2418028, 2462848, 2435956, 2453884, 2444917, 2426992, 2310496, 2328416, 2328412, 2337380, 2337376, 62729
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryOrbitBlock3 : Array (ℕ) := #[
  53761, 11613576, 11622540, 11631504, 11631506, 11622542, 11658372, 2265697, 11676288, 11685252, 11685254, 11676290,
  11712120, 11721084, 2426995, 11739000, 11747964, 11756928, 11765892, 11774856, 11783820, 6850817, 11801736, 11810700,
  11765894, 11774858, 11810702, 11801738, 6850819, 11783822, 11712122, 11721086, 11756930, 11747966, 11739002, 2426993,
  1987981, 11936040, 11945004, 11953968, 11953970, 11945006, 11980836, 331381, 11998752, 12007716, 12007718, 11998754,
  12034584, 12043548, 6295543, 12061464, 12070428, 12079392, 12088356, 12097320, 12106284, 2982593, 12124200, 12133164,
  12088358, 12097322, 12133166, 12124202, 2982595, 12106286, 12034586, 12043550, 12079394, 12070430, 12061466, 6295541,
  2041751, 12258504, 12097327, 12276420, 12285384, 12294348, 12303312, 6134199, 12321228, 12330192, 12339156, 12348120,
  12357084, 12366048, 492691, 12383964, 12392928, 12401892, 12410856, 12419820, 12428784, 3036375, 12446700, 12455664,
  12464628, 12473592, 12482556, 12491520, 3197721, 12509436, 12518400, 12527364, 12536328, 12545292, 12554256, 6349317,
  5856529, 12581124, 12590088, 12599052, 12608016, 12616980, 12625944, 2597169, 12643860, 12652824, 12661788, 12670752,
  12679716, 12688680, 2758501, 12706596, 12715560, 12724524, 12733488, 12742452, 12751416, 1047857, 12769332, 12778296,
  12787260, 12796224, 12805188, 12814152, 7182251, 12832068, 12841032, 12849996, 12858960, 12867924, 12876888, 2812291,
  5856531, 12581126, 12616982, 12608018, 12599054, 12590090, 12625946, 2597171, 12670754, 12661790, 12652826, 12643862,
  12841034, 12849998, 2812289, 12876890, 12867926, 12858962, 12787262, 12796226, 12832070, 7182249, 12814154, 12805190,
  12733490, 12742454, 12778298, 12769334, 1047859, 12751418, 12679718, 12688682, 12724526, 12715562, 12706597, 2758503,
  2041749, 12258506, 12294350, 12285386, 12276422, 12097325, 12303314, 6134197, 12348122, 12339158, 12330194, 12321230,
  12518402, 12527366, 6349319, 12554258, 12545294, 12536330, 12464630, 12473594, 12509438, 3197723, 12491522, 12482558,
  12410858, 12419822, 12455666, 12446702, 3036373, 12428786, 12357086, 12366050, 12401894, 12392930, 12383966, 492689,
  376177, 13548300, 13557264, 13566228, 13566230, 13557266, 11980837, 1943185, 13611000, 13619964, 13619966, 13611002,
  12357095, 13655784, 3072235, 13673700, 13682664, 13691628, 13700592, 13709556, 13718520, 6205901, 13736436, 13745400,
  13700594, 13709558, 13745402, 13736438, 6205903, 13718522, 12357093, 13655786, 13691630, 13682666, 13673702, 3072233,
  2310493, 11613577, 13879692, 13888656, 13888658, 13879694, 13915524, 8977, 13933440, 13942404, 13942406, 13933442,
  13969272, 13978236, 6940387, 13996152, 14005116, 14014080, 14023044, 11622549, 14040960, 2337377, 14058876, 14067840,
  14023046, 11622551, 14067842, 14058878, 2337379, 14040962, 13969274, 13978238, 14014082, 14005118, 13996154, 6940385,
  2686811, 14193180, 12742459, 14211096, 14220060, 14229024, 14237988, 5811735, 14255904, 14264868, 14273832, 14282796,
  14291760, 14300724, 1137427, 14318640, 14327604, 14336568, 14345532, 14354496, 12751417, 2713683, 14381364, 14390328,
  14399292, 14408256, 12778305, 14426172, 2722649, 14444088, 14453052, 14462016, 14470980, 14479944, 14488908, 7316601,
  6179017, 14515776, 14524740, 14533704, 14542668, 14551632, 14560596, 1952157, 14578512, 12007721, 14596428, 14605392,
  14614356, 14623320, 3081193, 12383967, 14650188, 14659152, 14668116, 13557273, 14686032, 403073, 14703948, 14712912,
  14721876, 14730840, 14739804, 14748768, 6214871, 14766684, 14775648, 14784612, 14793576, 12392935, 14811492, 3108083,
  6179019, 14515778, 14551634, 14542670, 14533706, 14524742, 14560598, 1952159, 14605394, 14596430, 12007723, 14578514,
  14775650, 14784614, 3108081, 14811494, 12392933, 14793578, 14721878, 14730842, 14766686, 6214869, 14748770, 14739806,
  14668118, 13557275, 14712914, 14703950, 403075, 14686034, 14614358, 14623322, 14659154, 14650190, 12383965, 3081195,
  2686809, 14193182, 14229026, 14220062, 14211098, 12742457, 14237990, 5811733, 14282798, 14273834, 14264870, 14255906,
  14453054, 14462018, 7316603, 14488910, 14479946, 14470982, 14399294, 14408258, 14444090, 2722651, 14426174, 12778307,
  14345534, 14354498, 14390330, 14381366, 2713681, 12751419, 14291762, 14300726, 14336570, 14327606, 14318641, 1137425
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryOrbitBlock4 : Array (ℕ) := #[
  429947, 14515779, 13709563, 15500808, 15509772, 14730849, 12303313, 2910891, 15545592, 15554556, 15563520, 15572484,
  12034595, 15590400, 2104495, 15608316, 15617280, 15626244, 15635208, 15644172, 15653136, 6259683, 15671052, 15680016,
  15688980, 15697944, 15706908, 15715872, 6421017, 15733788, 12518405, 15751704, 15760668, 15769632, 15778596, 3126009,
  2633017, 12581127, 15814416, 15823380, 15832344, 15841308, 14237989, 976167, 15868176, 14273841, 14264875, 15895044,
  15904008, 15912972, 5972983, 15930888, 15939852, 15948816, 15957780, 12616985, 15975696, 2668881, 15993612, 16002576,
  16011540, 12590099, 16029456, 16038420, 2659915, 16056336, 16065300, 16074264, 16083228, 16092192, 16101156, 7262849,
  2364251, 16128024, 11774863, 16145940, 16154904, 16163868, 16172832, 6779139, 16190748, 16199712, 16199719, 16217628,
  13969283, 16235544, 170203, 13996155, 14005121, 16271364, 16280328, 16289292, 11783821, 2391135, 16316160, 16325124,
  16334088, 16343052, 11810709, 16360968, 2400101, 16378884, 16387848, 16396812, 16405776, 16414740, 16423704, 6994137,
  6394123, 16450572, 15697955, 16468488, 16477452, 16486416, 16495380, 2946749, 16513296, 12339165, 16531212, 16540176,
  16549140, 16558104, 2113453, 12061467, 16584972, 16593936, 16602900, 14551637, 13718521, 456831, 16638720, 14739811,
  16656636, 16665600, 15680025, 16683516, 6268649, 16701432, 16710396, 16719360, 16728324, 12545303, 16746240, 3134971,
  6232799, 16773108, 15644179, 16791024, 16799988, 16665609, 16817904, 2919863, 16835820, 16844784, 12330199, 16862700,
  16871664, 16880628, 2140353, 16898544, 12070433, 16916460, 16925424, 16486421, 15733791, 6429973, 16961244, 16970208,
  16979172, 14524751, 13745409, 17006040, 465797, 14766685, 17032908, 17041872, 17050836, 17059800, 12554259, 3161857,
  2848145, 17095620, 17104584, 17113548, 17122512, 12796233, 17140428, 7101601, 17158344, 17167308, 17176272, 17185236,
  16065307, 17203152, 6026747, 16101157, 16092201, 17238972, 17247936, 17256900, 17265864, 2875043, 17283780, 12805195,
  17301696, 17310660, 17319624, 17328588, 2883999, 12832069, 14453057, 17364408, 17373372, 14479955, 14488911, 1191189,
  1020961, 14193183, 14408267, 17436048, 17445012, 14354501, 12625945, 2588199, 17480832, 17489796, 17498760, 17507724,
  12841039, 17525640, 2803331, 17543556, 17552520, 17561484, 17570448, 15814425, 15975697, 5883413, 17606268, 16029463,
  17624184, 17104595, 17319629, 17651052, 7173283, 17265867, 12679725, 17686872, 17695836, 17704800, 17713764, 2749541,
  2955709, 12258507, 17749584, 17758548, 17767512, 17776476, 14560597, 340353, 17803344, 13619969, 14596439, 17830212,
  16871675, 17848128, 6304501, 15608319, 16584977, 17883948, 17892912, 11945013, 17910828, 2014877, 17928744, 17937708,
  17946672, 12294355, 17964588, 17973552, 2991563, 17991468, 16549149, 18009384, 18018348, 15617287, 16898545, 6331391,
  3170827, 18063120, 12473603, 18081036, 18090000, 18098964, 16495381, 6170057, 18125832, 15563529, 16844791, 18152700,
  14775655, 18170616, 501649, 13673703, 14650193, 18206436, 18215400, 17776481, 12106285, 2068635, 18251220, 17964595,
  18269136, 18278100, 12455673, 18296016, 3045341, 18313932, 17032913, 18331848, 18340812, 15769643, 16746243, 6358279,
  6823933, 16128027, 16343063, 18403488, 18412452, 16289297, 18430368, 2274669, 18448284, 11685257, 18466200, 18475164,
  18484128, 18493092, 2435953, 11739003, 18519960, 18528924, 18537888, 13879701, 14040961, 80657, 18573708, 14067851,
  18591624, 16163875, 16325133, 18618492, 6859787, 16378885, 18484137, 18654312, 18663276, 11747971, 18681192, 2462855,
  7146399, 17095621, 17256907, 18725964, 18734928, 17310669, 18752844, 2624059, 18770760, 17498769, 12661799, 18797628,
  18806592, 18815556, 2785401, 17713765, 12715565, 18851376, 18860340, 15841313, 16056339, 5892381, 18896160, 16002587,
  18914076, 14229031, 14390337, 18940944, 1056827, 14444089, 18967812, 18976776, 18985740, 17552527, 12876891, 2839177,
  3009489, 19030512, 18278111, 19048428, 19057392, 12419825, 16817907, 6143169, 19093212, 15554561, 16531223, 19120080,
  16710403, 19137996, 6385155, 15778597, 17059809, 19173816, 19182780, 17749593, 17991471, 2077603, 19218600, 12133175,
  19236516, 18098971, 19254432, 19263396, 3206679, 12509437, 14614365, 19299216, 19308180, 13682671, 14811495, 528551
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryOrbitBlock5 : Array (ℕ) := #[
  1020963, 14193181, 14354503, 17445014, 17436050, 14408265, 12625947, 2588197, 17507726, 17498762, 17489798, 17480834,
  12679727, 17686874, 2749543, 17713766, 17704802, 17695838, 17624186, 17104593, 17265865, 7173281, 17651054, 17319631,
  17570450, 15814427, 16029461, 17606270, 5883415, 15975699, 12841037, 17525642, 17561486, 17552522, 17543557, 2803329,
  2955711, 12258505, 17776478, 17767514, 17758550, 17749586, 14560599, 340355, 17830214, 14596437, 13619971, 17803346,
  16549151, 18009386, 6331389, 16898547, 15617285, 18018350, 17946674, 12294353, 17991470, 2991561, 17973554, 17964590,
  17892914, 11945015, 17937710, 17928746, 2014879, 17910830, 16871673, 17848130, 17883950, 16584979, 15608317, 6304503,
  3009491, 19030514, 12419827, 19057394, 19048430, 18278109, 16817905, 6143171, 19120082, 16531221, 15554563, 19093214,
  14614367, 19299218, 528549, 14811493, 13682669, 19308182, 19236518, 18098969, 12509439, 3206677, 19263398, 19254434,
  19182782, 17749595, 12133173, 19218602, 2077601, 17991469, 16710401, 19137998, 19173818, 17059811, 15778599, 6385153,
  7146397, 17095623, 17310671, 18734930, 18725966, 17256905, 18752845, 2624057, 18797630, 12661797, 17498771, 18770762,
  18967814, 18976778, 2839179, 12876889, 17552525, 18985742, 18914078, 14229029, 14444091, 1056825, 18940946, 14390339,
  18860342, 15841315, 16002585, 18896162, 5892383, 16056337, 18806594, 18815558, 18851378, 12715567, 17713767, 2785403,
  6823935, 16128025, 16289299, 18412454, 18403490, 16343061, 18430370, 2274671, 18475166, 18466202, 11685259, 18448286,
  18484139, 18654314, 2462853, 18681193, 11747969, 18663278, 18591626, 16163873, 16378887, 6859785, 18618494, 16325135,
  18537890, 13879703, 14067849, 18573710, 80659, 14040963, 18484130, 18493094, 18528926, 18519962, 11739001, 2435955,
  3170825, 18063121, 18098966, 18090002, 18081038, 12473601, 16495383, 6170059, 18152702, 16844789, 15563531, 18125834,
  17032915, 18331850, 6358277, 16746241, 15769641, 18340814, 18269138, 18278102, 18313934, 3045343, 18296018, 12455675,
  18215402, 17776483, 17964593, 18251222, 2068633, 12106287, 14775653, 18170618, 18206438, 14650195, 13673701, 501651,
  429945, 14515777, 14730851, 15509774, 15500810, 13709561, 12303315, 2910889, 15572486, 15563522, 15554558, 15545594,
  12518407, 15751706, 3126011, 15778598, 15769634, 15760670, 15688982, 15697946, 15733790, 6421019, 15715874, 15706910,
  15635210, 15644174, 15680018, 15671054, 6259681, 15653138, 12034593, 15590402, 15626246, 15617282, 15608318, 2104493,
  2633019, 12581125, 15841310, 15832346, 15823382, 15814418, 14237991, 976165, 15895046, 14264873, 14273843, 15868178,
  16065302, 16074266, 7262851, 16101158, 16092194, 16083230, 16011542, 12590097, 16056338, 2659913, 16038422, 16029458,
  15957782, 12616987, 16002578, 15993614, 2668883, 15975698, 15904010, 15912974, 15948818, 15939854, 15930889, 5972981,
  2848147, 17095622, 12796235, 17122514, 17113550, 17104586, 17140429, 7101603, 17185238, 17176274, 17167310, 17158346,
  14453059, 17364410, 1191191, 14488909, 14479953, 17373374, 17301698, 17310662, 12832071, 2883997, 17328590, 17319626,
  17247938, 17256902, 12805193, 17283782, 2875041, 17265866, 16065305, 17203154, 17238974, 16092203, 16101159, 6026745,
  6232797, 16773110, 16665611, 16799990, 16791026, 15644177, 16817906, 2919861, 16862702, 12330197, 16844786, 16835822,
  17032910, 17041874, 3161859, 12554257, 17059802, 17050838, 16979174, 14524749, 14766687, 465799, 17006042, 13745411,
  16925426, 16486423, 16970210, 16961246, 6429975, 15733789, 16871666, 16880630, 16916462, 12070435, 16898546, 2140355,
  6394121, 16450573, 16486418, 16477454, 16468490, 15697953, 16495382, 2946751, 16540178, 16531214, 12339167, 16513298,
  16710398, 16719362, 3134969, 16746242, 12545301, 16728326, 16656638, 16665602, 16701434, 6268651, 16683518, 15680027,
  16602902, 14551639, 14739809, 16638722, 456829, 13718523, 16549142, 16558106, 16593938, 16584974, 12061465, 2113455,
  2364249, 16128026, 16163870, 16154906, 16145942, 11774861, 16172834, 6779137, 16217630, 16199717, 16199714, 16190750,
  16387850, 16396814, 6994139, 16423705, 16414742, 16405778, 16334090, 16343054, 16378886, 2400103, 16360970, 11810711,
  16280330, 16289294, 16325126, 16316162, 2391133, 11783823, 13969281, 16235546, 16271366, 14005123, 13996153, 170201
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryOrbitBlock6 : Array (ℕ) := #[
  53767, 11622550, 11613582, 11631510, 11631514, 11622546, 11712121, 2426991, 11721094, 11747974, 11739010, 11756938,
  11658378, 11676298, 2265703, 11685258, 11685262, 11676294, 11765898, 11810706, 11774862, 6850815, 11801742, 11783826,
  11765902, 11783830, 11774866, 11801746, 6850821, 11810710, 11712125, 11756934, 11721090, 11739006, 11747970, 2426997,
  2041741, 12097323, 12258514, 12285394, 12276430, 12294358, 12357094, 492687, 12366058, 12392938, 12383974, 12401902,
  12303322, 12321238, 6134203, 12339166, 12330202, 12348130, 12464638, 12482565, 12473602, 3197717, 12491530, 12509446,
  12410866, 12428794, 12419830, 12446710, 3036379, 12455674, 12518410, 12536338, 12527374, 12554266, 12545302, 6349313,
  1987987, 11945014, 11936046, 11953974, 11953978, 11945010, 12034594, 6295539, 12043558, 12070438, 12061474, 12079402,
  11980842, 11998762, 331387, 12007722, 12007726, 11998758, 12088362, 12133170, 12097326, 2982591, 12124206, 12106290,
  12088366, 12106294, 12097330, 12124210, 2982597, 12133174, 12034590, 12079398, 12043554, 12061470, 12070434, 6295545,
  5856535, 12616986, 12581130, 12599058, 12608022, 12590094, 12841038, 2812293, 12850002, 12867929, 12876894, 12858966,
  12625950, 12670758, 2597161, 12652827, 12661794, 12643866, 12733494, 12778302, 12742458, 1047855, 12769338, 12751422,
  12787266, 12832074, 12796230, 12814158, 7182245, 12805194, 12679722, 12724530, 12688686, 12706602, 12715566, 2758507,
  5856539, 12590098, 12581134, 12608026, 12599062, 12616990, 12679726, 2758511, 12688690, 12715570, 12706603, 12724534,
  12625954, 12643870, 2597165, 12661798, 12652833, 12670762, 12787270, 12805198, 12796234, 7182241, 12814162, 12832078,
  12733498, 12751426, 12742462, 12769342, 1047861, 12778306, 12841042, 12858970, 12850006, 12876898, 12867925, 2812287,
  2041745, 12294354, 12258510, 12276426, 12285390, 12097329, 12518406, 6349309, 12527370, 12545298, 12554262, 12536334,
  12303318, 12348126, 6134207, 12330198, 12339162, 12321234, 12410862, 12455670, 12419826, 3036383, 12446706, 12428790,
  12464634, 12509442, 12473598, 12491526, 3197713, 12482559, 12357090, 12401898, 12366054, 12383970, 12392934, 492693,
  429937, 13709559, 14515783, 15509782, 15500818, 14730845, 12034585, 2104491, 15590410, 15617290, 15608326, 15626254,
  12303323, 15545602, 2910895, 15563530, 15554566, 15572494, 15688990, 15706917, 15697954, 6421013, 15715882, 15733798,
  15635218, 15653146, 15644182, 15671062, 6259687, 15680026, 12518409, 15760678, 15751714, 15778606, 15769642, 3126005,
  2364241, 11774859, 16128034, 16154914, 16145950, 16163878, 13969273, 170199, 16235554, 14005125, 13996159, 16271374,
  16172842, 16190758, 6779143, 16199715, 16199722, 16217638, 16334098, 11810705, 16343062, 2400105, 16360978, 16378894,
  16280338, 11783831, 16289302, 16316170, 2391139, 16325134, 16387857, 16405786, 16396822, 16423711, 16414741, 6994133,
  2633027, 15814426, 12581131, 15832354, 15823390, 15841318, 15904009, 5972979, 15912982, 15939861, 15930895, 15948826,
  14237999, 15868186, 976171, 14264871, 14273837, 15895054, 16011550, 16029466, 12590089, 2659911, 16038430, 16056346,
  15957790, 15975706, 12616989, 15993622, 2668877, 16002586, 16065310, 16083238, 16074274, 16101166, 16092202, 7262853,
  6232789, 15644175, 16773118, 16799998, 16791034, 16665605, 16871674, 2140349, 16880638, 12070437, 16898554, 16916470,
  16817914, 16835830, 2919853, 12330195, 16844794, 16862710, 16979182, 13745405, 14524741, 465801, 17006050, 14766695,
  16925434, 15733795, 16486425, 16961254, 6429983, 16970209, 17032918, 17050846, 17041882, 12554263, 17059810, 3161867,
  6394119, 15697945, 16450579, 16477462, 16468498, 16486426, 16549150, 2113463, 16558114, 16584982, 12061471, 16593946,
  16495390, 16513306, 2946753, 16531222, 12339161, 16540186, 16656646, 15680021, 16665610, 6268653, 16683526, 16701442,
  16602910, 13718531, 14551641, 16638730, 456835, 14739807, 16710406, 16728334, 16719370, 16746250, 12545293, 3134967,
  2848149, 17104594, 17095630, 17122522, 17113558, 12796229, 16065303, 6026737, 17203162, 16092197, 16101167, 17238982,
  17140435, 17158354, 7101611, 17176273, 17167317, 17185246, 17301706, 17319634, 17310670, 2884003, 17328598, 12832079,
  17247946, 17265874, 17256910, 17283790, 2875033, 12805191, 14453061, 17373382, 17364418, 14488915, 14479945, 1191185
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryOrbitBlock7 : Array (ℕ) := #[
  376183, 13557274, 13548306, 13566234, 13566238, 13557270, 12357085, 3072231, 13655794, 13682674, 13673710, 13691638,
  11980843, 13611010, 1943191, 13619970, 13619974, 13611006, 13700598, 13745406, 13709562, 6205899, 13736442, 13718526,
  13700602, 13718530, 13709566, 13736446, 6205905, 13745410, 12357089, 13691634, 13655790, 13673706, 13682670, 3072237,
  2686801, 12742455, 14193190, 14220070, 14211106, 14229034, 14291761, 1137423, 14300734, 14327613, 14318647, 14336578,
  14237998, 14255914, 5811739, 14273842, 14264878, 14282806, 14399302, 12778301, 14408266, 2722653, 14426182, 14444098,
  14345542, 12751427, 14354506, 14381374, 2713687, 14390338, 14453062, 14470990, 14462026, 14488918, 14479954, 7316597,
  2310499, 13879702, 11613583, 13888662, 13888666, 13879698, 13969282, 6940383, 13978246, 14005126, 13996162, 14014090,
  13915530, 13933450, 8983, 13942407, 13942413, 13933446, 14023050, 14067846, 11622541, 2337375, 14058882, 14040966,
  14023054, 14040970, 11622545, 14058886, 2337381, 14067850, 13969278, 14014086, 13978242, 13996158, 14005122, 6940389,
  6179023, 14551638, 14515782, 14533710, 14542674, 14524746, 14775654, 3108077, 14784618, 12392937, 14811498, 14793582,
  14560602, 14605398, 1952149, 12007719, 14596434, 14578518, 14668122, 14712917, 13557265, 403071, 14703954, 14686038,
  14721882, 14766690, 14730846, 14748774, 6214865, 14739810, 14614362, 14659158, 14623326, 12383975, 14650194, 3081199,
  6179027, 14524750, 14515786, 14542678, 14533714, 14551642, 14614366, 3081203, 14623330, 14650198, 12383971, 14659162,
  14560606, 14578522, 1952153, 14596438, 12007725, 14605402, 14721886, 14739814, 14730850, 6214861, 14748778, 14766694,
  14668126, 14686042, 13557269, 14703958, 403077, 14712913, 14775658, 14793586, 14784622, 14811502, 12392931, 3108073,
  2686805, 14229030, 14193186, 14211102, 14220066, 12742461, 14453058, 7316593, 14462022, 14479950, 14488914, 14470986,
  14237994, 14282802, 5811743, 14264874, 14273838, 14255910, 14345538, 14390334, 14354502, 2713691, 14381370, 12751423,
  14399298, 14444094, 14408262, 14426178, 2722647, 12778297, 14291765, 14336574, 14300730, 14318646, 14327607, 1137429,
  1020967, 14354499, 14193191, 17436054, 17445018, 14408261, 12679717, 2749539, 17686878, 17704805, 17713770, 17695842,
  12625951, 17507730, 2588207, 17489799, 17498766, 17480838, 17570454, 16029465, 15814417, 5883411, 17606274, 15975703,
  17624190, 17265875, 17104589, 17651058, 7173285, 17319627, 12841041, 17561490, 17525646, 17543562, 17552526, 2803325,
  3009481, 12419823, 19030518, 19048434, 19057398, 18278105, 14614357, 528545, 19299222, 13682673, 14811503, 19308186,
  16817915, 19120086, 6143161, 15554559, 16531217, 19093218, 19182786, 12133169, 17749585, 2077605, 19218606, 17991479,
  19236522, 12509443, 18098973, 19263402, 3206687, 19254435, 16710405, 19173822, 19138002, 15778603, 17059801, 6385163,
  2955715, 17776482, 12258515, 17758554, 17767518, 17749590, 16549141, 6331385, 18009390, 15617289, 16898551, 18018354,
  14560603, 17830218, 340345, 13619967, 14596433, 17803350, 17892918, 17937713, 11945005, 2014875, 17928750, 17910834,
  17946678, 17991474, 12294357, 17973558, 2991557, 17964594, 16871669, 17883954, 17848134, 15608327, 16584975, 6304507,
  6823939, 16289295, 16128035, 18403494, 18412458, 16343057, 18484129, 2462849, 18654318, 11747973, 18681198, 18663282,
  18430374, 18475170, 2274661, 11685255, 18466205, 18448290, 18537894, 14067845, 13879693, 80655, 18573714, 14040967,
  18591630, 16378891, 16163877, 18618498, 6859781, 16325125, 18484134, 18528930, 18493098, 11739011, 18519963, 2435959,
  7146407, 17310661, 17095627, 18725970, 18734934, 17256909, 18967815, 2839183, 18976782, 17552529, 12876899, 18985746,
  18752850, 18797634, 2624061, 17498761, 12661793, 18770766, 18860346, 16002581, 15841311, 5892373, 18896166, 16056347,
  18914082, 14444095, 14229033, 18940950, 1056821, 14390329, 18806597, 18851382, 18815562, 17713771, 12715563, 2785393,
  3170829, 18098970, 18063126, 18081042, 18090006, 12473597, 17032911, 6358281, 18331854, 15769637, 16746251, 18340818,
  16495387, 18152706, 6170055, 15563521, 16844793, 18125838, 18215406, 17964597, 17776479, 2068643, 18251226, 12106291,
  18269142, 18313938, 18278106, 18296022, 3045339, 12455665, 14775657, 18206442, 18170622, 13673711, 14650191, 501655
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryOrbitBlock8 : Array (ℕ) := #[
  1020971, 14408257, 14193187, 17445022, 17436058, 14354505, 12841035, 2803321, 17525650, 17552530, 17543563, 17561494,
  12625955, 17480842, 2588203, 17498770, 17489805, 17507734, 17624194, 17319633, 17104585, 7173279, 17651062, 17265871,
  17570458, 15975707, 15814421, 17606278, 5883417, 16029459, 12679721, 17695846, 17686882, 17713774, 17704801, 2749545,
  3170823, 12473593, 18063127, 18090010, 18081046, 18098974, 14775651, 501659, 18170626, 14650197, 13673707, 18206446,
  16495391, 18125842, 6170061, 16844787, 15563525, 18152710, 18269146, 12455669, 18278110, 3045345, 18296026, 18313942,
  18215410, 12106295, 17776485, 18251230, 2068639, 17964591, 17032917, 18340822, 18331858, 16746247, 15769633, 6358275,
  2955719, 17749594, 12258511, 17767522, 17758558, 17776486, 16871665, 6304511, 17848138, 16584981, 15608323, 17883958,
  14560607, 17803354, 340349, 14596429, 13619973, 17830222, 17946682, 17964598, 12294351, 2991553, 17973562, 17991478,
  17892922, 17910838, 11945009, 17928754, 2014881, 17937709, 16549145, 18018358, 18009394, 16898555, 15617283, 6331381,
  7146403, 17256903, 17095631, 18734938, 18725974, 17310665, 18806593, 2785397, 18815566, 12715569, 17713775, 18851386,
  18752851, 18770770, 2624055, 12661789, 17498765, 18797638, 18914086, 14390333, 14229027, 1056817, 18940954, 14444099,
  18860350, 16056343, 15841317, 18896170, 5892377, 16002577, 18967821, 18985750, 18976786, 12876895, 17552523, 2839187,
  6823943, 16343053, 16128031, 18412462, 18403498, 16289301, 18484138, 2435963, 18493102, 18519969, 11739007, 18528934,
  18430378, 18448294, 2274665, 18466201, 11685261, 18475174, 18591634, 16325129, 16163871, 6859777, 18618502, 16378895,
  18537898, 14040971, 13879697, 18573718, 80661, 14067841, 18484133, 18663286, 18654322, 18681199, 11747967, 2462845,
  3009485, 18278101, 19030522, 19057402, 19048438, 12419829, 16710399, 6385159, 19138006, 17059805, 15778607, 19173826,
  16817911, 19093222, 6143165, 16531213, 15554565, 19120090, 19236526, 19254441, 18098967, 3206683, 19263406, 12509447,
  19182790, 17991475, 17749589, 19218610, 2077599, 12133165, 14614361, 19308190, 19299226, 14811499, 13682667, 528541,
  429941, 14730841, 14515787, 15500814, 15509778, 13709565, 12518403, 3126001, 15751710, 15769638, 15778602, 15760674,
  12303319, 15572490, 2910899, 15554562, 15563526, 15545598, 15635214, 15680022, 15644178, 6259691, 15671058, 15653142,
  15688986, 15733794, 15697950, 15715878, 6421009, 15706911, 12034589, 15626250, 15590406, 15608322, 15617286, 2104497,
  2848143, 12796225, 17095626, 17113554, 17122518, 17104590, 14453055, 1191181, 17364414, 14479949, 14488919, 17373378,
  17140434, 17185242, 7101607, 17167311, 17176277, 17158350, 17247942, 12805197, 17256906, 2875037, 17283786, 17265870,
  17301702, 12832075, 17310666, 17328594, 2884007, 17319630, 16065309, 17238978, 17203158, 16101163, 16092193, 6026741,
  2633023, 15841314, 12581135, 15823386, 15832350, 15814422, 16065306, 7262847, 16074270, 16092198, 16101162, 16083234,
  14237995, 15895050, 976175, 14273833, 14264877, 15868182, 15957786, 16002582, 12616983, 2668873, 15993618, 15975702,
  16011546, 16056342, 12590093, 16038426, 2659917, 16029462, 15904013, 15948822, 15912978, 15930894, 15939855, 5972985,
  6394125, 16486422, 16450578, 16468494, 16477458, 15697949, 16710402, 3134973, 16719366, 12545297, 16746246, 16728330,
  16495386, 16540182, 2946747, 12339157, 16531218, 16513302, 16602906, 14739813, 14551635, 456839, 16638726, 13718527,
  16656642, 16701438, 16665606, 16683522, 6268647, 15680017, 16549146, 16593942, 16558110, 12061475, 16584978, 2113459,
  6232793, 16665601, 16773114, 16791030, 16799994, 15644181, 17032914, 3161863, 17041878, 17059806, 12554267, 17050842,
  16817910, 16862706, 2919857, 16844790, 12330201, 16835826, 16925430, 16970213, 16486419, 6429979, 16961250, 15733799,
  16979178, 14766691, 14524745, 17006046, 465795, 13745401, 16871670, 16916466, 16880634, 16898550, 12070431, 2140345,
  2364245, 16163874, 16128030, 16145946, 16154910, 11774865, 16387851, 6994129, 16396818, 16414745, 16423710, 16405782,
  16172838, 16217634, 6779147, 16199718, 16199721, 16190754, 16280334, 16325130, 16289298, 2391143, 16316166, 11783827,
  16334094, 16378890, 16343058, 16360974, 2400099, 11810701, 13969277, 16271370, 16235550, 13996163, 14005119, 170205
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryOrbitBlock9 : Array (ℕ) := #[
  161233, 13978239, 13978247, 34839912, 34848876, 13978241, 11765893, 2373207, 34884696, 18403493, 18618499, 34911564,
  11765899, 34911570, 2373215, 18403491, 18618501, 34884702, 34974240, 16190757, 16190749, 6797055, 35010060, 16190755,
  35027976, 16405787, 16405781, 35054844, 7012045, 16405779, 11765901, 34884704, 34911572, 18403499, 18618493, 2373209,
  2095525, 12043551, 18009391, 35162280, 35171244, 17848133, 13700593, 438903, 35207064, 14533709, 14748775, 35233932,
  15688991, 35251848, 6403087, 16468491, 16961249, 35287668, 35296632, 12321237, 18125833, 2928821, 35332452, 19120091,
  35350368, 12536339, 19173825, 35377236, 3143935, 18340815, 15635217, 35413056, 35422020, 16799995, 16683517, 6241757,
  2095531, 17848131, 12043559, 35162286, 35171250, 18009393, 15635209, 6241755, 35413062, 16799997, 16683523, 35422026,
  13700599, 35233938, 438911, 14533707, 14748777, 35207070, 35296638, 19120085, 12321229, 2928819, 35332458, 18125839,
  35350374, 18340823, 12536333, 35377242, 3143937, 19173817, 15688985, 35287674, 35251854, 16468499, 16961247, 6403089,
  5964013, 15912975, 15912983, 35806968, 35815932, 15912977, 17570449, 2650953, 35851752, 12599057, 18896171, 35878620,
  17570455, 35878626, 2650945, 12599055, 18896165, 35851758, 35941296, 14255913, 14255905, 994083, 35977116, 14255911,
  35995032, 17238979, 17238981, 36021900, 7289715, 17238973, 17570457, 35851760, 35878628, 12599063, 18896163, 2650951,
  6017775, 16074265, 16074271, 36129336, 36021901, 16074273, 17624187, 2866079, 36174108, 18734937, 12814159, 36200976,
  17624195, 36200982, 2866073, 18734929, 12814161, 36174114, 36263652, 17185241, 17185239, 7128481, 36299472, 17185247,
  36317388, 14470991, 14470985, 36344256, 1209097, 14470983, 17624189, 36174116, 36200984, 18734935, 12814153, 2866071,
  2095533, 18009385, 17848139, 35162288, 35171252, 12043553, 15688983, 6403081, 35287676, 16468493, 16961255, 35251853,
  15635215, 35422028, 6241763, 16799989, 16683525, 35413064, 35296640, 18125841, 19120083, 2928827, 35332460, 12321235,
  35350376, 19173823, 18340817, 35377244, 3143929, 12536331, 13700601, 35207072, 35233940, 14533715, 14748769, 438905,
  483721, 13655787, 14784619, 36773964, 36782928, 14623325, 12088357, 2050707, 36818748, 17758553, 17973559, 36845616,
  12464639, 36863532, 3179791, 18081039, 19263405, 36899352, 35296633, 15545601, 16513297, 6152129, 36944124, 16835827,
  35350371, 15760679, 17050841, 36988896, 6367243, 16728327, 12410865, 37024716, 37033680, 19048439, 18296017, 3018449,
  2418025, 11721087, 18654319, 37096356, 37105320, 18493097, 14023045, 71697, 37141140, 13888661, 14058887, 37168008,
  16334099, 34911569, 6841849, 16145943, 16316165, 37221732, 37230696, 11676297, 18448285, 2283629, 37266516, 18475175,
  37284432, 11756935, 18528933, 37105329, 2453891, 18663279, 16280337, 34884705, 37356060, 16154911, 16360969, 6868751,
  2794367, 17525643, 12850003, 37418736, 37427700, 18976785, 15957781, 5901341, 35851753, 15832353, 16038427, 37490376,
  14399303, 37508292, 1038889, 14211099, 14381369, 37544112, 37553076, 17507729, 12643861, 2606127, 37588896, 18770767,
  37606812, 17695847, 12724533, 37633680, 2776433, 18851377, 17301701, 37669500, 36200979, 17113559, 17283783, 7164319,
  6286573, 15590403, 16880639, 35162285, 37750080, 16558109, 17892913, 2005917, 37785900, 11953973, 17928755, 37812768,
  19182787, 36845621, 2973625, 12276423, 18251225, 37866492, 37875456, 13611009, 14578513, 349313, 37911276, 14605403,
  37929192, 15626251, 16593945, 35171253, 6322427, 16916461, 18215409, 36818757, 38000820, 12285391, 19218603, 3000527,
  6340347, 15751705, 16719367, 43211307, 35377243, 17041881, 17946675, 2086567, 37866501, 17767521, 12124211, 38000823,
  18269147, 37033691, 3054309, 19057393, 12446705, 38188824, 38197788, 15572489, 16862703, 6161097, 35332463, 16540187,
  38251512, 13691635, 14659161, 38278380, 519587, 14793579, 19236521, 36899359, 38323152, 18090007, 12491521, 3188751,
  2740581, 17686873, 18815567, 38385828, 37633681, 12688685, 16011543, 5874453, 38430600, 15823385, 15993623, 35878631,
  17247943, 38475372, 7191207, 17122513, 17328597, 36174115, 37553085, 17480841, 18797631, 2615095, 38555952, 12670763,
  38573868, 17561491, 18985745, 37427707, 2821249, 12858963, 14345541, 38636544, 38645508, 14220067, 14426173, 1065791
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryOrbitBlock10 : Array (ℕ) := #[
  483727, 14623323, 13655795, 36773970, 36782934, 14784621, 12410857, 3018447, 37024722, 19048433, 18296023, 37033686,
  12088363, 36845622, 2050715, 17758551, 17973561, 36818754, 35296639, 16835829, 15545593, 6152127, 36944130, 16513303,
  35350379, 16728335, 15760673, 36988902, 6367245, 17050839, 12464633, 36899358, 36863538, 18081047, 19263397, 3179793,
  2740573, 12688683, 17686879, 38385833, 37633687, 18815561, 14345533, 1065785, 38636550, 14220069, 14426179, 38645514,
  16011551, 35878625, 5874445, 15823383, 15993617, 38430606, 37553077, 12670757, 17480833, 2615097, 38555958, 18797639,
  38573871, 12858971, 17561493, 37427709, 2821255, 18985743, 17247945, 36174117, 38475378, 17122519, 17328589, 7191215,
  2418031, 18493095, 11721095, 37096359, 37105326, 18654321, 16280329, 6868745, 34884697, 16154913, 16360975, 37356066,
  14023051, 37168014, 71689, 13888659, 14058881, 37141146, 37230702, 18475169, 11676289, 2283627, 37266521, 18448291,
  37284438, 18663287, 11756937, 37105321, 2453885, 18528925, 16334093, 37221738, 34911567, 16145951, 16316163, 6841855,
  6286579, 16558107, 15590411, 35162283, 37750086, 16880633, 18215401, 3000521, 36818749, 12285393, 19218611, 38000826,
  17892919, 37812773, 2005909, 11953971, 17928749, 37785906, 37875462, 14605397, 13611001, 349311, 37911282, 14578519,
  37929198, 16916467, 15626253, 35171245, 6322421, 16593937, 19182789, 37866498, 36845619, 12276431, 18251223, 2973631,
  6340355, 17041873, 15751711, 43211315, 35377245, 16719369, 19236519, 3188759, 36899361, 18090009, 12491527, 38323155,
  17946683, 38000831, 2086569, 17767513, 12124205, 37866493, 38197794, 16540181, 15572487, 6161089, 35332457, 16862711,
  38251518, 14793587, 13691637, 38278386, 519581, 14659153, 18269141, 38188830, 37033685, 19057399, 12446703, 3054301,
  2794361, 18976777, 17525651, 37418742, 37427706, 12850005, 17301699, 7164321, 37669506, 17113553, 17283791, 36200987,
  15957787, 37490382, 5901339, 15832345, 16038429, 35851759, 37553082, 18770769, 17507727, 2606135, 37588899, 12643867,
  37606817, 18851383, 17695841, 37633686, 2776431, 12724525, 14399297, 37544118, 37508298, 14211107, 14381367, 1038895,
  1128457, 14300727, 14300735, 40641816, 40650780, 14300729, 12733489, 2695767, 38636551, 17436053, 18940951, 37508297,
  12733495, 37508295, 2695775, 17436051, 18940953, 38636553, 35941297, 15868185, 15868177, 5829651, 40811928, 15868183,
  36317391, 17373383, 17373377, 40856700, 7334509, 17373375, 12733497, 38636545, 37508303, 17436059, 18940945, 2695769,
  3063265, 12366051, 19299223, 36773969, 38278387, 18170621, 14668117, 394113, 41008896, 13566233, 14703959, 41035764,
  16979183, 35233937, 6196933, 15500811, 16638725, 41089488, 37875457, 11998761, 17803345, 1961117, 37911287, 17830223,
  38251515, 12401899, 18206445, 36782937, 3099119, 19308183, 16602909, 35207073, 41223780, 15509779, 17006041, 6223835,
  3063271, 18170619, 12366059, 36773967, 38278389, 19299225, 16602901, 6223829, 35207065, 15509781, 17006047, 41223786,
  14668123, 41035769, 394105, 13566231, 14703953, 41008902, 37875463, 17830217, 11998753, 1961115, 37911281, 17803351,
  38251523, 19308191, 12401901, 36782929, 3099113, 18206437, 16979177, 41089494, 35233935, 15500819, 16638723, 6196939,
  6931417, 16235547, 16235555, 34839915, 41617680, 16235549, 18537889, 2328417, 37141141, 11631509, 18573719, 37168019,
  18537895, 37168013, 2328409, 11631507, 18573713, 37141147, 41743020, 13933449, 13933441, 26895, 41778840, 13933447,
  41796756, 16271371, 16271373, 34848877, 6967251, 16271365, 18537897, 37141149, 37168011, 11631515, 18573711, 2328415,
  7307631, 17364409, 17364415, 41931048, 36344257, 17364417, 18914079, 2731615, 37544121, 17445021, 12769343, 38645511,
  18914087, 38645519, 2731617, 17445013, 12769337, 37544113, 42065340, 15895049, 15895047, 5838613, 35977119, 15895055,
  42119064, 14336575, 14336577, 40650781, 1164303, 14336569, 18914081, 37544119, 38645513, 17445019, 12769335, 2731609,
  3063273, 19299217, 18170627, 36773975, 38278381, 12366053, 16979175, 6196941, 41089496, 15500813, 16638731, 35233943,
  16602907, 41223788, 6223827, 15509773, 17006049, 35207071, 37875465, 17803353, 17830215, 1961123, 37911279, 11998759,
  38251517, 18206443, 19308185, 36782935, 3099111, 12401893, 14668125, 41008904, 41035767, 13566239, 14703951, 394111
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryOrbitBlock11 : Array (ℕ) := #[
  1182219, 14462017, 14462023, 41931051, 40856701, 14462025, 12787263, 2857105, 37669507, 18725969, 17651059, 38475377,
  12787271, 38475375, 2857111, 18725967, 17651061, 37669509, 36263653, 17158353, 17158345, 7119519, 42745716, 17158351,
  35995035, 16083239, 16083233, 42790488, 6044653, 16083231, 12787265, 37669501, 38475383, 18725975, 17651053, 2857113,
  3117039, 12527365, 18331855, 43211312, 36988903, 19138001, 14721879, 474763, 41089497, 14542677, 13736447, 41223783,
  16656647, 35422031, 6277617, 16791027, 15671057, 43023252, 38197789, 12348125, 19093213, 2937789, 36944135, 18152711,
  37929195, 12079399, 17883957, 37750089, 2131391, 18018351, 16925433, 35287675, 43157544, 16477459, 15715873, 6412047,
  3117047, 19137999, 12527371, 43211304, 36988905, 18331857, 16925425, 6412055, 35287677, 16477461, 15715879, 43157547,
  14721887, 41223791, 474765, 14542669, 13736441, 41089489, 38197795, 18152705, 12348123, 2937781, 36944129, 19093219,
  37929203, 18018359, 12079401, 37750081, 2131385, 17883949, 16656641, 43023258, 35422025, 16791035, 15671055, 6277609,
  7253881, 17203155, 17203163, 36129339, 42790489, 17203157, 18860341, 2677841, 38430601, 12608025, 17606279, 37490387,
  18860347, 37490381, 2677839, 12608017, 17606273, 38430607, 42065341, 14282801, 14282799, 1003045, 40811931, 14282807,
  43730484, 15948823, 15948825, 35815933, 5999859, 15948817, 18860349, 38430609, 37490379, 12608023, 17606271, 2677847,
  6985167, 16396813, 16396819, 43864776, 35054845, 16396821, 18591627, 2409067, 37221741, 18412461, 11801747, 37356063,
  18591635, 37356071, 2409069, 18412453, 11801741, 37221733, 43999068, 16217633, 16217631, 6806017, 35010063, 16217639,
  41796759, 14014087, 14014089, 41617681, 197079, 14014081, 18591629, 37221739, 37356065, 18412459, 11801739, 2409061,
  3117041, 18331849, 19138007, 43211310, 36988897, 12527373, 16656639, 6277615, 43023260, 16791029, 15671063, 35422023,
  16925431, 43157552, 6412049, 16477453, 15715881, 35287669, 38197797, 19093221, 18152703, 2937787, 36944127, 12348131,
  37929197, 17883955, 18018353, 37750087, 2131383, 12079393, 14721881, 41089495, 41223785, 14542675, 13736439, 474757,
  483729, 14784613, 14623331, 36773972, 36782936, 13655789, 12464631, 3179785, 36899360, 18081041, 19263403, 36863537,
  12410863, 37033688, 3018455, 19048431, 18296025, 37024724, 35296641, 16513305, 16835821, 6152135, 36944132, 15545599,
  35350373, 17050847, 16728329, 36988904, 6367237, 15760671, 12088365, 36818756, 36845624, 17758559, 17973553, 2050709,
  2794359, 12849997, 18976783, 37418741, 37427708, 17525645, 14399295, 1038897, 37544120, 14211101, 14381375, 37508300,
  17301707, 36200981, 7164313, 17113551, 17283785, 37669508, 37553084, 12643869, 18770761, 2606129, 37588904, 17507735,
  37606815, 12724531, 18851385, 37633688, 2776439, 17695839, 15957789, 35851761, 37490384, 15832351, 16038421, 5901347,
  2740579, 18815559, 12688691, 38385831, 37633689, 17686881, 17247937, 7191209, 36174109, 17122521, 17328595, 38475380,
  14345539, 38645516, 1065783, 14220061, 14426181, 38636552, 37553083, 18797633, 12670755, 2615089, 38555957, 17480839,
  38573876, 18985751, 12858965, 37427701, 2821257, 17561485, 16011545, 38430608, 35878623, 15823391, 15993615, 5874451,
  6286581, 16880631, 16558115, 35162291, 37750088, 15590405, 19182781, 2973633, 37866500, 12276425, 18251231, 36845627,
  18215407, 38000828, 3000519, 12285385, 19218605, 36818755, 37875464, 14578521, 14605395, 349319, 37911284, 13611007,
  37929200, 16593943, 16916469, 35171251, 6322419, 15626245, 17892921, 37785908, 37812771, 11953979, 17928747, 2005915,
  6340349, 16719361, 17041879, 43211309, 35377237, 15751713, 18269139, 3054307, 38188832, 19057401, 12446711, 37033683,
  19236527, 38323160, 3188753, 18090001, 12491529, 36899353, 38197796, 16862705, 16540179, 6161095, 35332455, 15572495,
  38251520, 14659159, 14793581, 38278388, 519579, 13691629, 17946677, 37866499, 38000825, 17767519, 12124203, 2086561,
  2418033, 18654313, 18493103, 37096364, 37105328, 11721089, 16334091, 6841857, 37221740, 16145945, 16316171, 34911575,
  16280335, 37356068, 6868743, 16154905, 16360977, 34884703, 37230704, 18448293, 18475167, 2283635, 37266519, 11676295,
  37284437, 18528931, 18663281, 37105327, 2453883, 11756929, 14023053, 37141148, 37168016, 13888667, 14058879, 71695
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryOrbitBlock12 : Array (ℕ) := #[
  161235, 13978237, 13978243, 34848878, 34839914, 13978245, 11765895, 2373205, 34911566, 18618497, 18403495, 34884698,
  11765903, 34884706, 2373211, 18618495, 18403497, 34911574, 35027977, 16405785, 16405777, 7012047, 35054846, 16405783,
  34974242, 16190759, 16190753, 35010062, 6797053, 16190751, 11765897, 34911568, 34884700, 18618503, 18403489, 2373213,
  2095527, 12043549, 17848135, 35171246, 35162282, 18009389, 13700595, 438901, 35233934, 14748773, 14533711, 35207066,
  15635219, 35413058, 6241759, 16683519, 16799993, 35422022, 35350370, 12536337, 18340813, 3143933, 35377238, 19173827,
  35296634, 12321239, 19120089, 35332454, 2928823, 18125835, 15688989, 35251849, 35287670, 16961251, 16468489, 6403085,
  2095535, 18009387, 12043555, 35171254, 35162290, 17848137, 15688981, 6403083, 35251855, 16961253, 16468495, 35287678,
  13700603, 35207074, 438907, 14748771, 14533713, 35233942, 35350378, 19173821, 12536329, 3143931, 35377246, 18340819,
  35296642, 18125843, 12321233, 35332462, 2928825, 19120081, 15635213, 35422030, 35413066, 16683527, 16799991, 6241761,
  6017773, 16074267, 16074275, 36021903, 36129338, 16074269, 17624185, 2866077, 36200978, 12814157, 18734939, 36174110,
  17624191, 36174118, 2866069, 12814155, 18734933, 36200986, 36317390, 14470989, 14470981, 1209099, 36344258, 14470987,
  36263654, 17185243, 17185245, 36299473, 7128483, 17185237, 17624193, 36200980, 36174112, 12814163, 18734931, 2866075,
  5964015, 15912973, 15912979, 35815934, 35806969, 15912981, 17570451, 2650955, 35878622, 18896169, 12599059, 35851754,
  17570459, 35851762, 2650949, 18896161, 12599061, 35878630, 35995034, 17238977, 17238975, 7289713, 36021902, 17238983,
  35941298, 14255915, 14255909, 35977118, 994081, 14255907, 17570453, 35878624, 35851756, 18896167, 12599053, 2650947,
  2095529, 17848129, 18009395, 35171248, 35162284, 12043557, 15635211, 6241753, 35422024, 16683521, 16799999, 35413060,
  15688987, 35287672, 6403091, 16961245, 16468497, 35251852, 35350372, 18340821, 19173819, 3143939, 35377240, 12536335,
  35296636, 19120087, 18125837, 35332456, 2928817, 12321231, 13700597, 35233936, 35207068, 14748779, 14533705, 438909,
  483723, 13655785, 14623327, 36782930, 36773966, 14784617, 12088359, 2050705, 36845618, 17973557, 17758555, 36818750,
  12410867, 37024718, 3018451, 18296019, 19048437, 37033682, 35350369, 15760677, 16728325, 6367241, 36988898, 17050843,
  35296635, 15545603, 16835825, 36944126, 6152131, 16513299, 12464637, 36863533, 36899354, 19263407, 18081037, 3179789,
  2418027, 11721085, 18493099, 37105322, 37096358, 18654317, 14023047, 71699, 37168010, 14058885, 13888663, 37141142,
  16280339, 34884707, 6868749, 16360971, 16154909, 37356062, 37284433, 11756933, 18663277, 2453889, 37105331, 18528935,
  37230698, 11676299, 18475173, 37266518, 2283631, 18448287, 16334097, 34911571, 37221734, 16316167, 16145941, 6841851,
  2740583, 17686875, 12688687, 37633683, 38385830, 18815565, 16011541, 5874455, 35878629, 15993621, 15823387, 38430602,
  14345543, 38636546, 1065789, 14426175, 14220065, 38645510, 38573870, 17561489, 12858961, 2821251, 37427705, 18985747,
  37553087, 17480843, 12670761, 38555953, 2615093, 18797629, 17247941, 38475374, 36174113, 17328599, 17122515, 7191205,
  6340345, 15751707, 17041883, 35377241, 43211305, 16719365, 17946673, 2086565, 38000821, 12124209, 17767523, 37866503,
  19236523, 36899357, 3188749, 12491523, 18090005, 38323154, 38251514, 13691633, 14793577, 519585, 38278382, 14659163,
  38197790, 15572491, 16540185, 35332461, 6161099, 16862701, 18269145, 37033689, 38188826, 12446707, 19057395, 3054311,
  6286575, 15590401, 16558111, 37750082, 35162287, 16880637, 17892915, 2005919, 37812770, 17928753, 11953975, 37785902,
  18215411, 36818759, 3000525, 19218601, 12285389, 38000822, 37929194, 15626249, 16916463, 6322425, 35171255, 16593947,
  37875458, 13611011, 14605401, 37911278, 349315, 14578515, 19182785, 36845623, 37866494, 18251227, 12276421, 2973627,
  2794365, 17525641, 18976787, 37427702, 37418737, 12850001, 15957783, 5901343, 37490378, 16038425, 15832355, 35851755,
  17301703, 37669502, 7164317, 17283781, 17113557, 36200977, 37606814, 17695845, 18851379, 2776435, 37633682, 12724535,
  37553078, 17507731, 18770765, 37588898, 2606125, 12643863, 14399301, 37508294, 37544114, 14381371, 14211097, 1038891
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryOrbitBlock13 : Array (ℕ) := #[
  483731, 14784615, 13655791, 36782938, 36773974, 14623329, 12464629, 3179787, 36863539, 19263401, 18081043, 36899362,
  12088367, 36818758, 2050711, 17973555, 17758557, 36845626, 35350375, 17050845, 15760669, 6367239, 36988906, 16728331,
  35296643, 16513307, 15545597, 36944134, 6152133, 16835823, 12410861, 37033690, 37024726, 18296027, 19048429, 3018453,
  2794357, 12849999, 17525647, 37427710, 37418743, 18976781, 14399293, 1038899, 37508302, 14381373, 14211103, 37544122,
  15957791, 35851763, 5901345, 16038423, 15832349, 37490386, 37606813, 12724529, 17695837, 2776437, 37633690, 18851387,
  37553086, 12643871, 17507733, 37588905, 2606131, 18770763, 17301705, 36200983, 37669510, 17283787, 17113549, 7164315,
  2418035, 18654315, 11721091, 37105330, 37096365, 18493101, 16334089, 6841859, 34911573, 16316169, 16145947, 37221742,
  14023055, 37141150, 71693, 14058877, 13888665, 37168018, 37284439, 18528929, 11756931, 2453881, 37105325, 18663283,
  37230706, 18448295, 11676293, 37266517, 2283633, 18475165, 16280333, 37356070, 34884701, 16360979, 16154907, 6868741,
  6340351, 16719363, 15751715, 35377239, 43211311, 17041877, 18269137, 3054305, 37033681, 12446709, 19057403, 38188834,
  17946679, 37866497, 2086563, 12124201, 17767517, 38000827, 38251522, 14659157, 13691631, 519577, 38278390, 14793583,
  38197798, 16862707, 15572493, 35332453, 6161093, 16540177, 19236525, 38323161, 36899355, 12491531, 18090003, 3188755,
  6286583, 16880629, 15590407, 37750090, 35162289, 16558113, 19182783, 2973635, 36845625, 18251229, 12276427, 37866502,
  17892923, 37785910, 2005913, 17928745, 11953977, 37812769, 37929202, 16593941, 15626247, 6322417, 35171249, 16916471,
  37875466, 14578523, 13611005, 37911286, 349317, 14605393, 18215405, 38000830, 36818753, 19218607, 12285387, 3000517,
  2740577, 18815557, 17686883, 37633691, 38385829, 12688689, 17247939, 7191211, 38475382, 17328593, 17122523, 36174111,
  16011547, 38430610, 5874449, 15993613, 15823389, 35878621, 38573877, 18985749, 17561487, 2821259, 37427703, 12858967,
  37553081, 18797635, 17480837, 38555959, 2615091, 12670753, 14345537, 38645518, 38636554, 14426183, 14220063, 1065781,
  1182217, 14462019, 14462027, 40856703, 41931049, 14462021, 12787261, 2857107, 38475379, 17651057, 18725971, 37669505,
  12787267, 37669503, 2857115, 17651055, 18725973, 38475381, 35995033, 16083237, 16083229, 6044655, 42790490, 16083235,
  36263655, 17158355, 17158349, 42745717, 7119517, 17158347, 12787269, 38475373, 37669511, 17651063, 18725965, 2857109,
  3117037, 12527367, 19138003, 36988901, 43211314, 18331853, 14721877, 474761, 41223781, 13736445, 14542679, 41089499,
  16925435, 35287673, 6412045, 15715875, 16477457, 43157546, 37929193, 12079397, 18018349, 2131389, 37750091, 17883959,
  38197791, 12348127, 18152709, 36944133, 2937791, 19093215, 16656645, 35422029, 43023254, 15671059, 16791025, 6277619,
  3117043, 18331851, 12527375, 36988899, 43211308, 19138005, 16656637, 6277613, 35422021, 15671061, 16791031, 43023262,
  14721883, 41089493, 474759, 13736437, 14542673, 41223787, 37929199, 17883953, 12079395, 2131381, 37750085, 18018355,
  38197799, 19093223, 12348129, 36944125, 2937785, 18152701, 16925429, 43157553, 35287671, 15715883, 16477455, 6412051,
  6985165, 16396815, 16396823, 35054847, 43864777, 16396817, 18591625, 2409065, 37356061, 11801745, 18412463, 37221743,
  18591631, 37221737, 2409063, 11801737, 18412457, 37356067, 41796757, 14014085, 14014083, 197077, 41617683, 14014091,
  43999070, 16217635, 16217637, 35010061, 6806019, 16217629, 18591633, 37356069, 37221735, 11801743, 18412455, 2409071,
  7253883, 17203153, 17203159, 42790491, 36129337, 17203161, 18860343, 2677843, 37490385, 17606277, 12608027, 38430603,
  18860351, 38430611, 2677845, 17606269, 12608021, 37490377, 43730485, 15948821, 15948819, 5999857, 35815935, 15948827,
  42065343, 14282803, 14282805, 40811929, 1003047, 14282797, 18860345, 37490383, 38430605, 17606275, 12608019, 2677837,
  3117045, 19137997, 18331859, 36988907, 43211306, 12527369, 16925427, 6412053, 43157545, 15715877, 16477463, 35287679,
  16656643, 43023256, 6277611, 15671053, 16791033, 35422027, 37929201, 18018357, 17883951, 2131387, 37750083, 12079403,
  38197793, 18152707, 19093217, 36944131, 2937783, 12348121, 14721885, 41223789, 41089491, 13736443, 14542671, 474767
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryOrbitBlock14 : Array (ℕ) := #[
  1128459, 14300725, 14300731, 40650782, 40641817, 14300733, 12733491, 2695765, 37508299, 18940949, 17436055, 38636549,
  12733499, 38636547, 2695771, 18940947, 17436057, 37508301, 36317389, 17373381, 17373373, 7334511, 40856702, 17373379,
  35941299, 15868187, 15868181, 40811930, 5829649, 15868179, 12733493, 37508293, 38636555, 18940955, 17436049, 2695773,
  3063267, 12366049, 18170623, 38278385, 36773971, 19299221, 14668119, 394115, 41035766, 14703957, 13566235, 41008898,
  16602911, 35207075, 6223833, 17006043, 15509777, 41223782, 38251513, 12401897, 19308181, 3099117, 36782939, 18206447,
  37875459, 11998763, 17830221, 37911285, 1961119, 17803347, 16979181, 35233939, 41089490, 16638727, 15500809, 6196935,
  3063275, 19299219, 12366055, 38278383, 36773973, 18170625, 16979173, 6196943, 35233941, 16638729, 15500815, 41089498,
  14668127, 41008906, 394109, 14703949, 13566237, 41035765, 38251519, 18206441, 12401895, 3099109, 36782933, 19308187,
  37875467, 17803355, 11998757, 37911277, 1961121, 17830213, 16602905, 41223790, 35207069, 17006051, 15509775, 6223825,
  7307629, 17364411, 17364419, 36344259, 41931050, 17364413, 18914077, 2731613, 38645509, 12769341, 17445023, 37544123,
  18914083, 37544117, 2731611, 12769333, 17445017, 38645515, 42119065, 14336573, 14336571, 1164301, 40650783, 14336579,
  42065342, 15895051, 15895053, 35977117, 5838615, 15895045, 18914085, 38645517, 37544115, 12769339, 17445015, 2731619,
  6931419, 16235545, 16235551, 41617682, 34839913, 16235553, 18537891, 2328419, 37168017, 18573717, 11631511, 37141143,
  18537899, 37141151, 2328413, 18573709, 11631513, 37168009, 41796758, 16271369, 16271367, 6967249, 34848879, 16271375,
  41743022, 13933451, 13933445, 41778841, 26893, 13933443, 18537893, 37168015, 37141145, 18573715, 11631505, 2328411,
  3063269, 18170617, 19299227, 38278391, 36773965, 12366057, 16602903, 6223831, 41223784, 17006045, 15509783, 35207067,
  16979179, 41089492, 6196937, 16638721, 15500817, 35233933, 38251521, 19308189, 18206439, 3099115, 36782931, 12401903,
  37875461, 17830219, 17803349, 37911283, 1961113, 11998755, 14668121, 41035768, 41008900, 14703955, 13566229, 394107,
  483725, 14623321, 14784623, 36782932, 36773968, 13655793, 12410859, 3018445, 37033684, 18296021, 19048435, 37024720,
  12464635, 36899356, 3179795, 19263399, 18081045, 36863536, 35350377, 16728333, 17050837, 6367247, 36988900, 15760675,
  35296637, 16835831, 16513301, 36944128, 6152125, 15545595, 12088361, 36845620, 36818752, 17973563, 17758549, 2050713,
  2740575, 12688681, 18815563, 37633685, 38385832, 17686877, 14345535, 1065787, 38645512, 14426177, 14220071, 38636548,
  17247947, 36174119, 7191213, 17328591, 17122517, 38475376, 38573869, 12858969, 18985741, 2821253, 37427711, 17561495,
  37553079, 12670759, 18797637, 38555956, 2615099, 17480835, 16011549, 35878627, 38430604, 15993619, 15823381, 5874447,
  2794363, 18976779, 12850007, 37427704, 37418740, 17525649, 17301697, 7164323, 36200985, 17283789, 17113555, 37669504,
  14399299, 37544116, 1038893, 14381365, 14211105, 37508296, 37606816, 18851381, 12724527, 2776429, 37633684, 17695843,
  37553080, 18770771, 12643865, 37588897, 2606133, 17507725, 15957785, 37490380, 35851757, 16038431, 15832347, 5901337,
  6340353, 17041875, 16719371, 35377247, 43211313, 15751709, 19236517, 3188757, 38323153, 12491525, 18090011, 36899363,
  18269143, 38188828, 3054303, 12446701, 19057397, 37033687, 38251516, 14793585, 14659155, 519583, 38278384, 13691639,
  38197792, 16540183, 16862709, 35332459, 6161091, 15572485, 17946681, 38000829, 37866495, 12124207, 17767515, 2086571,
  6286577, 16558105, 16880635, 37750084, 35162281, 15590409, 18215403, 3000523, 38000824, 19218609, 12285395, 36818751,
  19182791, 37866496, 2973629, 18251221, 12276429, 36845617, 37929196, 16916465, 16593939, 6322423, 35171247, 15626255,
  37875460, 14605399, 14578517, 37911280, 349309, 13611003, 17892917, 37812772, 37785904, 17928751, 11953969, 2005911,
  2418029, 18493093, 18654323, 37105324, 37096357, 11721093, 16280331, 6868747, 37356064, 16360973, 16154915, 34884699,
  16334095, 37221736, 6841853, 16316161, 16145949, 34911565, 37284436, 18663285, 18528927, 2453887, 37105323, 11756939,
  37230700, 18475171, 18448289, 37266520, 2283625, 11676291, 14023049, 37168012, 37141144, 14058883, 13888657, 71691
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryOrbitBlock15 : Array (ℕ) := #[
  53765, 11622548, 11622544, 11631512, 11631508, 11613580, 11712123, 2426989, 11756936, 11739008, 11747972, 11721092,
  11712124, 11756932, 2426999, 11747968, 11739004, 11721088, 11765900, 11783828, 11810708, 6850823, 11801744, 11774864,
  11765896, 11810704, 11783824, 11801740, 6850813, 11774860, 11658376, 11676296, 11676292, 11685260, 11685256, 2265701,
  2041743, 12097321, 12294356, 12276428, 12285392, 12258512, 12357092, 492685, 12401900, 12383972, 12392936, 12366056,
  12518408, 12536336, 6349315, 12545300, 12554264, 12527372, 12410864, 12428792, 12455672, 3036377, 12446708, 12419828,
  12464636, 12482564, 12509444, 12491528, 3197719, 12473600, 12303320, 12321236, 12348128, 12330200, 12339164, 6134201,
  2041747, 12294352, 12097331, 12285388, 12276424, 12258508, 12518404, 6349311, 12536332, 12554260, 12545296, 12527368,
  12357088, 12401896, 492695, 12392932, 12383968, 12366052, 12464632, 12509440, 12482557, 3197715, 12491524, 12473596,
  12410860, 12455668, 12428788, 12446704, 3036381, 12419824, 12303316, 12348124, 12321232, 12339160, 12330196, 6134205,
  5856537, 12590096, 12616988, 12599060, 12608024, 12581132, 12679724, 2758509, 12724532, 12706601, 12715568, 12688688,
  12841040, 12858968, 2812285, 12867927, 12876896, 12850004, 12733496, 12751424, 12778304, 1047863, 12769340, 12742460,
  12787268, 12805196, 12832076, 12814160, 7182243, 12796232, 12625952, 12643868, 12670760, 12652832, 12661796, 2597167,
  5856533, 12616984, 12590092, 12608020, 12599056, 12581128, 12841036, 2812295, 12858964, 12876892, 12867928, 12850000,
  12679720, 12724528, 2758505, 12715564, 12706600, 12688684, 12787264, 12832072, 12805192, 7182247, 12814156, 12796228,
  12733492, 12778300, 12751420, 12769336, 1047853, 12742456, 12625948, 12670756, 12643864, 12661792, 12652825, 2597163,
  1987985, 11945012, 11945008, 11953976, 11953972, 11936044, 12034592, 6295537, 12079400, 12061472, 12070436, 12043556,
  12034588, 12079396, 6295547, 12070432, 12061468, 12043552, 12088364, 12106292, 12133172, 2982599, 12124208, 12097328,
  12088360, 12133168, 12106288, 12124204, 2982589, 12097324, 11980840, 11998760, 11998756, 12007724, 12007720, 331385,
  429939, 13709557, 14730847, 15500816, 15509780, 14515781, 12034587, 2104489, 15626252, 15608324, 15617288, 15590408,
  12518411, 15760676, 3126007, 15769640, 15778604, 15751712, 15635216, 15653144, 15680024, 6259685, 15671060, 15644180,
  15688988, 15706916, 15733796, 15715880, 6421015, 15697952, 12303321, 15545600, 15572492, 15554564, 15563528, 2910893,
  2364243, 11774857, 16163876, 16145948, 16154912, 16128032, 13969275, 170197, 16271372, 13996157, 14005127, 16235552,
  16387856, 16405784, 6994135, 16414743, 16423709, 16396820, 16280336, 11783829, 16325132, 2391137, 16316168, 16289300,
  16334096, 11810707, 16378892, 16360976, 2400107, 16343060, 16172840, 16190756, 16217636, 16199720, 16199713, 6779141,
  2848151, 17104592, 12796231, 17113556, 17122520, 17095628, 16065301, 6026739, 17238980, 16101165, 16092199, 17203160,
  14453063, 17373380, 1191187, 14479947, 14488913, 17364416, 17247944, 17265872, 12805189, 2875035, 17283788, 17256908,
  17301704, 17319632, 12832077, 17328596, 2884001, 17310668, 17140433, 17158352, 17185244, 17167316, 17176275, 7101609,
  6394117, 15697947, 16486424, 16468496, 16477460, 16450577, 16549148, 2113461, 16593944, 12061469, 16584980, 16558112,
  16710404, 16728332, 3134965, 12545295, 16746248, 16719368, 16602908, 13718529, 14739805, 456833, 16638728, 14551643,
  16656644, 15680023, 16701440, 16683524, 6268655, 16665608, 16495388, 16513304, 16540184, 12339163, 16531220, 2946755,
  6232791, 15644173, 16665607, 16791032, 16799996, 16773116, 16871672, 2140351, 16916468, 16898552, 12070439, 16880636,
  17032916, 17050844, 3161865, 17059808, 12554261, 17041880, 16925432, 15733793, 16970211, 6429981, 16961252, 16486427,
  16979180, 13745407, 14766693, 17006048, 465803, 14524743, 16817912, 16835828, 16862708, 16844792, 12330193, 2919855,
  2633025, 15814424, 15841316, 15823388, 15832352, 12581129, 15904011, 5972977, 15948824, 15930893, 15939860, 15912980,
  16065308, 16083236, 7262855, 16092200, 16101164, 16074272, 15957788, 15975704, 16002584, 2668879, 15993620, 12616991,
  16011548, 16029464, 16056344, 16038428, 2659909, 12590091, 14237997, 15868184, 15895052, 14273839, 14264869, 976169
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryOrbitBlock16 : Array (ℕ) := #[
  429943, 14730843, 13709567, 15509776, 15500812, 14515785, 12518401, 3126003, 15760672, 15778600, 15769636, 15751708,
  12034591, 15626248, 2104499, 15617284, 15608320, 15590404, 15688984, 15733792, 15706909, 6421011, 15715876, 15697948,
  15635212, 15680020, 15653140, 15671056, 6259689, 15644176, 12303317, 15572488, 15545596, 15563524, 15554560, 2910897,
  2848141, 12796227, 17104588, 17122516, 17113552, 17095624, 14453053, 1191183, 17373376, 14488917, 14479951, 17364412,
  16065311, 17238976, 6026743, 16092195, 16101161, 17203156, 17301700, 12832073, 17319628, 2884005, 17328592, 17310664,
  17247940, 12805199, 17265868, 17283784, 2875039, 17256904, 17140432, 17185240, 17158348, 17176276, 17167309, 7101605,
  2364247, 16163872, 11774867, 16154908, 16145944, 16128028, 16387849, 6994131, 16405780, 16423708, 16414744, 16396816,
  13969279, 16271368, 170207, 14005117, 13996161, 16235548, 16334092, 16378888, 11810703, 2400097, 16360972, 16343056,
  16280332, 16325128, 11783825, 16316164, 2391141, 16289296, 16172836, 16217632, 16190752, 16199723, 16199716, 6779145,
  6232795, 16665603, 15644183, 16799992, 16791028, 16773112, 17032912, 3161861, 17050840, 12554265, 17059804, 17041876,
  16871668, 16916464, 2140347, 12070429, 16898548, 16880632, 16979176, 14766689, 13745403, 465793, 17006044, 14524747,
  16925428, 16970212, 15733797, 16961248, 6429977, 16486417, 16817908, 16862704, 16835824, 12330203, 16844788, 2919859,
  6394127, 16486420, 15697951, 16477456, 16468492, 16450576, 16710400, 3134975, 16728328, 16746244, 12545299, 16719364,
  16549144, 16593940, 2113457, 16584976, 12061473, 16558108, 16656640, 16701436, 15680019, 6268645, 16683520, 16665604,
  16602904, 14739815, 13718525, 16638724, 456837, 14551633, 16495384, 16540180, 16513300, 16531216, 12339159, 2946745,
  2633021, 15841312, 15814420, 15832348, 15823384, 12581133, 16065304, 7262845, 16083232, 16101160, 16092196, 16074268,
  15904012, 15948820, 5972987, 15939853, 15930892, 15912976, 16011544, 16056340, 16029460, 2659919, 16038424, 12590095,
  15957784, 16002580, 15975700, 15993616, 2668875, 12616981, 14237993, 15895048, 15868180, 14264879, 14273835, 976173,
  1020969, 14408259, 14354507, 17436056, 17445020, 14193185, 12841033, 2803323, 17561492, 17543561, 17552528, 17525648,
  12679723, 17695844, 2749547, 17704803, 17713772, 17686880, 17570456, 15975705, 16029457, 5883419, 17606276, 15814423,
  17624192, 17319635, 17265869, 17651060, 7173277, 17104587, 12625953, 17480840, 17507732, 17489804, 17498768, 2588201,
  3170821, 12473595, 18098972, 18081044, 18090008, 18063125, 14775649, 501657, 18206444, 13673705, 14650199, 18170624,
  17032919, 18340820, 6358273, 15769635, 16746245, 18331856, 18215408, 12106293, 17964589, 2068637, 18251228, 17776487,
  18269144, 12455671, 18313940, 18296024, 3045347, 18278108, 16495389, 18125840, 18152708, 15563527, 16844785, 6170063,
  3009487, 18278103, 12419831, 19048436, 19057400, 19030520, 16710397, 6385157, 19173824, 15778605, 17059807, 19138004,
  14614363, 19308188, 528543, 13682665, 14811497, 19299224, 19182788, 17991473, 12133167, 2077597, 19218608, 17749591,
  19236524, 19254440, 12509445, 19263404, 3206681, 18098965, 16817909, 19093220, 19120088, 15554567, 16531215, 6143167,
  6823941, 16343055, 16289303, 18403496, 18412460, 16128029, 18484136, 2435961, 18528932, 11739005, 18519968, 18493100,
  18484135, 18663284, 2462847, 11747965, 18681197, 18654320, 18537896, 14040969, 14067843, 80663, 18573716, 13879699,
  18591632, 16325131, 16378893, 18618500, 6859779, 16163869, 18430376, 18448292, 18475172, 11685263, 18466203, 2274667,
  7146401, 17256901, 17310667, 18725972, 18734936, 17095629, 18806595, 2785399, 18851384, 17713773, 12715571, 18815564,
  18967820, 18985748, 2839185, 17552521, 12876893, 18976784, 18860348, 16056341, 16002579, 5892379, 18896168, 15841319,
  18914084, 14390335, 14444097, 18940952, 1056819, 14229025, 18752849, 18770768, 18797636, 17498767, 12661791, 2624053,
  2955717, 17749592, 17776484, 17758556, 17767520, 12258509, 16871667, 6304509, 17883956, 15608321, 16584983, 17848136,
  16549147, 18018356, 6331383, 15617281, 16898553, 18009392, 17892920, 17910836, 17937711, 2014883, 17928752, 11945011,
  17946680, 17964596, 17991476, 17973560, 2991555, 12294349, 14560605, 17803352, 17830220, 13619975, 14596431, 340351
]

set_option maxRecDepth 8000 in
/-- A block of the five-bit finite certificate. -/
private def fiveTernaryOrbitBlock17 : Array (ℕ) := #[
  1020965, 14354497, 14408263, 17445016, 17436052, 14193189, 12679719, 2749537, 17695840, 17713768, 17704804, 17686876,
  12841043, 17561488, 2803327, 17552524, 17543560, 17525644, 17624188, 17265873, 17319625, 7173287, 17651056, 17104591,
  17570452, 16029467, 15975701, 17606272, 5883409, 15814419, 12625949, 17507728, 17480836, 17498764, 17489797, 2588205,
  3009483, 12419821, 18278107, 19057396, 19048432, 19030516, 14614359, 528547, 19308184, 14811501, 13682675, 19299220,
  16710407, 19173820, 6385161, 17059803, 15778601, 19138000, 19236520, 12509441, 19254433, 3206685, 19263400, 18098975,
  19182784, 12133171, 17991477, 19218604, 2077607, 17749587, 16817913, 19120084, 19093216, 16531219, 15554557, 6143163,
  3170831, 18098968, 12473599, 18090004, 18081040, 18063124, 17032909, 6358283, 18340816, 16746249, 15769639, 18331852,
  14775659, 18206440, 501653, 14650189, 13673709, 18170620, 18269140, 18313936, 12455667, 3045337, 18296020, 18278104,
  18215404, 17964599, 12106289, 18251224, 2068641, 17776477, 16495385, 18152704, 18125836, 16844795, 15563523, 6170053,
  7146405, 17310663, 17256911, 18734932, 18725968, 17095625, 18967813, 2839181, 18985744, 12876897, 17552531, 18976780,
  18806596, 18851380, 2785395, 12715561, 17713769, 18815560, 18914080, 14444093, 14390331, 1056823, 18940948, 14229035,
  18860344, 16002583, 16056345, 18896164, 5892375, 15841309, 18752848, 18797632, 18770764, 12661795, 17498763, 2624063,
  6823937, 16289293, 16343059, 18412456, 18403492, 16128033, 18484131, 2462851, 18663280, 18681196, 11747975, 18654316,
  18484132, 18528928, 2435957, 18519961, 11739009, 18493096, 18591628, 16378889, 16325127, 6859783, 18618496, 16163879,
  18537892, 14067847, 14040965, 18573712, 80653, 13879695, 18430372, 18475168, 18448288, 18466204, 11685253, 2274663,
  2955713, 17776480, 17749588, 17767516, 17758552, 12258513, 16549143, 6331387, 18018352, 16898549, 15617291, 18009388,
  16871671, 17883952, 6304505, 16584973, 15608325, 17848132, 17946676, 17991472, 17964592, 2991559, 17973556, 12294359,
  17892916, 17937712, 17910832, 17928748, 2014873, 11945007, 14560601, 17830216, 17803348, 14596435, 13619965, 340347,
  376181, 13557272, 13557268, 13566236, 13566232, 13548304, 12357087, 3072229, 13691636, 13673708, 13682672, 13655792,
  12357091, 13691632, 3072239, 13682668, 13673704, 13655788, 13700600, 13718528, 13745408, 6205907, 13736444, 13709564,
  13700596, 13745404, 13718524, 13736440, 6205897, 13709560, 11980841, 13611008, 13611004, 13619972, 13619968, 1943189,
  2686803, 12742453, 14229032, 14211104, 14220068, 14193188, 14291763, 1137421, 14336576, 14318645, 14327612, 14300732,
  14453060, 14470988, 7316599, 14479952, 14488916, 14462024, 14345540, 12751425, 14390336, 2713685, 14381372, 14354504,
  14399300, 12778303, 14444096, 14426180, 2722655, 14408264, 14237996, 14255912, 14282804, 14264876, 14273840, 5811737,
  2686807, 14229028, 12742463, 14220064, 14211100, 14193184, 14453056, 7316595, 14470984, 14488912, 14479948, 14462020,
  14291764, 14336572, 1137431, 14327605, 14318644, 14300728, 14399296, 14444092, 12778299, 2722645, 14426176, 14408260,
  14345536, 14390332, 12751421, 14381368, 2713689, 14354500, 14237992, 14282800, 14255908, 14273836, 14264872, 5811741,
  6179025, 14524748, 14551640, 14533712, 14542676, 14515784, 14614364, 3081201, 14659160, 12383969, 14650196, 14623328,
  14775656, 14793584, 3108075, 12392929, 14811500, 14784620, 14668124, 14686040, 14712915, 403079, 14703956, 13557271,
  14721884, 14739812, 14766692, 14748776, 6214863, 14730848, 14560604, 14578520, 14605400, 12007727, 14596436, 1952155,
  6179021, 14551636, 14524744, 14542672, 14533708, 14515780, 14775652, 3108079, 14793580, 14811496, 12392939, 14784616,
  14614360, 14659156, 3081197, 14650192, 12383973, 14623324, 14721880, 14766688, 14739808, 6214867, 14748772, 14730844,
  14668120, 14712916, 14686036, 14703952, 403069, 13557267, 14560600, 14605396, 14578516, 14596432, 12007717, 1952151,
  2310497, 13879700, 13879696, 13888664, 13888660, 11613581, 13969280, 6940381, 14014088, 13996160, 14005124, 13978244,
  13969276, 14014084, 6940391, 14005120, 13996156, 13978240, 14023052, 14040968, 14067848, 2337383, 14058884, 11622547,
  14023048, 14067844, 14040964, 14058880, 2337373, 11622543, 13915528, 13933448, 13933444, 13942412, 13942405, 8981
]

/-- The blocks of the five-bit finite certificate. -/
private def fiveTernaryOrbitBlocks : Array (Array (ℕ)) := #[
  fiveTernaryOrbitBlock0, fiveTernaryOrbitBlock1, fiveTernaryOrbitBlock2, fiveTernaryOrbitBlock3,
  fiveTernaryOrbitBlock4, fiveTernaryOrbitBlock5, fiveTernaryOrbitBlock6, fiveTernaryOrbitBlock7,
  fiveTernaryOrbitBlock8, fiveTernaryOrbitBlock9, fiveTernaryOrbitBlock10, fiveTernaryOrbitBlock11,
  fiveTernaryOrbitBlock12, fiveTernaryOrbitBlock13, fiveTernaryOrbitBlock14, fiveTernaryOrbitBlock15,
  fiveTernaryOrbitBlock16, fiveTernaryOrbitBlock17
]

/-- A five-bit representative and its positive integer tangent weights. -/
private def fiveTernaryCertificate (i : ℕ) : Fin 7776 × (Fin 6 → ℕ) :=
  (fiveTernaryTangentBlocks[i / 32]!)[i % 32]!


/-- Finite code table for serial composition of ternary permutations. -/
private def serialTernaryCode : Array (Array ℕ) :=
  #[#[0, 1, 2, 3, 4, 5], #[1, 0, 3, 2, 5, 4], #[2, 4, 0, 5, 1, 3],
    #[3, 5, 1, 4, 0, 2], #[4, 2, 5, 0, 3, 1], #[5, 3, 4, 1, 2, 0]]

/-- The inverse permutation codes. -/
private def inverseTernaryCode : Array ℕ := #[0, 1, 2, 4, 3, 5]

/-- Serial composition of encoded ternary permutations. -/
private def serialCode (a b : ℕ) : ℕ := (serialTernaryCode[a]!)[b]!

/-- The inverse of an encoded ternary permutation. -/
private def inverseCode (a : ℕ) : ℕ := inverseTernaryCode[a]!

/-- The base-six code for the response permutation at a given distance. -/
private def fiveDigit (n d : ℕ) : ℕ :=
  if d = 0 then 0 else n / (6 ^ (5 - d)) % 6

/-- Reads one packed five-bit orbit entry. -/
private def fiveOrbitEntry (n : ℕ) : ℕ :=
  (fiveTernaryOrbitBlocks[n / 432]!)[n % 432]!

/-- The representative before conjugation, normalized after optional distance reversal. -/
private def fiveOrientedDigit (rep d : ℕ) (flip : Bool) : ℕ :=
  if flip then serialCode (fiveDigit rep (5-d)) (inverseCode (fiveDigit rep 5))
  else fiveDigit rep d

/-- Reconstructs one distance code from a packed orbit witness. -/
private def fiveOrbitDigit (entry d : ℕ) : ℕ :=
  let rep := entry / 8952
  let p := entry / 2 % 6
  serialCode (serialCode p (fiveOrientedDigit rep d (entry % 2 == 1))) (inverseCode p)

/-- Checks the six distance codes against one packed orbit witness. -/
private def checkFiveOrbitEntry (n entry : ℕ) : Bool :=
  (entry / 8952 == (fiveTernaryCertificate (entry % 8952 / 12)).1.val) &&
    (List.range 6).all (fun d => fiveDigit n d == fiveOrbitDigit entry d)

/-- Checks a normalized rule using its own table entry. -/
private def checkFiveOrbit (n : ℕ) : Bool := checkFiveOrbitEntry n (fiveOrbitEntry n)

/-- Checks a block by visiting each entry once without looking up its table position. -/
private def checkFiveOrbitBlock (b : ℕ) : Bool :=
  (((fiveTernaryOrbitBlocks[b]!).toList).zipIdx (432 * b)).all
    (fun en => checkFiveOrbitEntry en.2 en.1)



/-- Interprets a natural code modulo six as a permutation label. -/
private def ternaryLabel (n : ℕ) : Fin 6 := ⟨n % 6, Nat.mod_lt _ (by decide)⟩

/-- The code multiplication table implements serial composition. -/
private theorem ternary_code_serial (a b : Fin 6) :
    ternaryPermutation (ternaryLabel (serialCode a.val b.val)) =
      (ternaryPermutation a).trans (ternaryPermutation b) := by
  have h : ∀ a b : Fin 6, ternaryPermutation (ternaryLabel (serialCode a.val b.val)) =
      (ternaryPermutation a).trans (ternaryPermutation b) := by decide
  exact h a b

/-- The inverse code table implements permutation inversion. -/
private theorem ternary_code_inverse (a : Fin 6) :
    ternaryPermutation (ternaryLabel (inverseCode a.val)) = (ternaryPermutation a).symm := by
  have h : ∀ a : Fin 6, ternaryPermutation (ternaryLabel (inverseCode a.val)) =
      (ternaryPermutation a).symm := by decide
  exact h a

/-- Valid permutation codes are fixed by reducing modulo six. -/
private theorem valid_serial_code (a b : Fin 6) : serialCode a.val b.val < 6 := by
  have h : ∀ a b : Fin 6, serialCode a.val b.val < 6 := by decide
  exact h a b

/-- Valid inverse codes are fixed by reducing modulo six. -/
private theorem valid_inverse_code (a : Fin 6) : inverseCode a.val < 6 := by
  have h : ∀ a : Fin 6, inverseCode a.val < 6 := by decide
  exact h a

/-- Every base-six digit is a valid ternary permutation code. -/
private theorem valid_five_digit (n d : ℕ) : fiveDigit n d < 6 := by
  unfold fiveDigit
  split
  · decide
  · exact Nat.mod_lt _ (by decide)

/-- The integer-coded normalized five-bit oracle. -/
private def fiveCodedRule (code : ℕ) (d : Fin 6) : Equiv.Perm (Fin 3) :=
  ternaryPermutation (ternaryLabel (fiveDigit code d.val))

/-- Any actual rule is represented after relabeling the output at distance zero. -/
private theorem normalized_five_rule_coded (σ : Fin 6 → Equiv.Perm (Fin 3)) :
    ∃ n : ℕ, n < 7776 ∧ normalizeTernaryRule σ = fiveCodedRule n := by
  choose p hp using fun d => ternary_permutation_surjective (normalizeTernaryRule σ d)
  let n : ℕ := (p 1).val * 1296 + (p 2).val * 216 + (p 3).val * 36 + (p 4).val * 6 + (p 5).val
  have h₁ := (p 1).isLt
  have h₂ := (p 2).isLt
  have h₃ := (p 3).isLt
  have h₄ := (p 4).isLt
  have h₅ := (p 5).isLt
  refine ⟨n, by dsimp only [n]; omega, ?_⟩
  funext d
  fin_cases d
  · apply Equiv.ext
    intro b
    simp [normalizeTernaryRule, fiveCodedRule, fiveDigit, ternaryLabel, ternaryPermutation]
  all_goals
    rw [← hp]
    unfold fiveCodedRule
    congr 1
    apply Fin.ext
    norm_num [ternaryLabel, fiveDigit, n]; omega

/-- The printed five-bit rule is the fixed representative of code zero in the orbit table. -/
private theorem five_representative_zero :
    fiveCodedRule (fiveTernaryCertificate 0).1.val = fiveBitPrintedTernaryRule := by decide

/-- Reversing the five-bit distances changes the Walsh shell by its weight sign. -/
private theorem five_reverse_shell_sign :
    ∀ j d : Fin 6, hammingKrawtchouk j d.rev = (-1 : ℤ) ^ j.val * hammingKrawtchouk j d := by
  decide

/-- Reversing a five-bit rule leaves the linear response Gram matrices unchanged. -/
private theorem five_reverse_rule_gram (σ : Fin 6 → Equiv.Perm (Fin 3)) (j : Fin 6) :
    ternaryShellGram (σ ∘ Fin.rev) j = ternaryShellGram σ j := by
  have hBlock (a b : Fin 3) : permutationShellBlock (σ ∘ Fin.rev) j a b =
      (-1 : ℤ) ^ j.val * permutationShellBlock σ j a b := by
    simp only [permutationShellBlock, Matrix.of_apply, Function.comp_apply]
    let f (d : Fin 6) := if σ d.rev b = a then hammingKrawtchouk j d else 0
    have h := (Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin 6)) f).symm
    have hRev (d : Fin 6) : Fin.revPerm d = d.rev := rfl
    calc
      _ = ∑ d : Fin 6, if σ d b = a then hammingKrawtchouk j d.rev else 0 := by
        simpa only [f, hRev, Fin.rev_rev] using h
      _ = _ := by
        rw [Finset.mul_sum]
        simp only [five_reverse_shell_sign, mul_ite, mul_zero]
  ext a b
  simp only [ternaryShellGram, Matrix.mul_apply, Matrix.transpose_apply, hBlock]
  apply Finset.sum_congr rfl
  intro d _
  have hS : ∀ j : Fin 6, ((-1 : ℤ) ^ j.val) ^ 2 = 1 := by decide
  calc
    _ = ((-1 : ℤ) ^ j.val) ^ 2 *
          (permutationShellBlock σ j d a * permutationShellBlock σ j d b) := by ring
    _ = _ := by rw [hS, one_mul]

/-- The reversal code exactly implements distance reversal and normalization. -/
private theorem five_oriented_digit_rule (rep : ℕ) (flip : Bool) (d : Fin 6) :
    ternaryPermutation (ternaryLabel (fiveOrientedDigit rep d.val flip)) =
      (if flip then normalizeTernaryRule (fiveCodedRule rep ∘ Fin.rev) else fiveCodedRule rep) d := by
  cases flip
  · rfl
  · have h₁ : (ternaryLabel (fiveDigit rep (5 - d.val))).val = fiveDigit rep (5 - d.val) :=
      Nat.mod_eq_of_lt (valid_five_digit _ _)
    have h₂ : (ternaryLabel (fiveDigit rep 5)).val = fiveDigit rep 5 :=
      Nat.mod_eq_of_lt (valid_five_digit _ _)
    have h₃ : (ternaryLabel (inverseCode (fiveDigit rep 5))).val = inverseCode (fiveDigit rep 5) := by
      refine Nat.mod_eq_of_lt ?_
      simpa only [h₂] using valid_inverse_code (ternaryLabel (fiveDigit rep 5))
    have hInvEq := ternary_code_inverse (ternaryLabel (fiveDigit rep 5))
    rw [h₂] at hInvEq
    have hSerialEq := ternary_code_serial (ternaryLabel (fiveDigit rep (5 - d.val)))
      (ternaryLabel (inverseCode (fiveDigit rep 5)))
    rw [h₁, h₃] at hSerialEq
    have hRev : d.rev.val = 5 - d.val := by
      change 6 - (d.val + 1) = 5 - d.val
      omega
    change ternaryPermutation (ternaryLabel (serialCode (fiveDigit rep (5 - d.val))
        (inverseCode (fiveDigit rep 5)))) =
      (fiveCodedRule rep d.rev).trans (fiveCodedRule rep (0 : Fin 6).rev).symm
    rw [hSerialEq, hInvEq]
    simp only [fiveCodedRule, hRev, Fin.val_rev_zero]
    rfl

/-- The oriented digit still lies in the six valid permutation codes. -/
private theorem valid_five_oriented_digit (rep d : ℕ) (flip : Bool) :
    fiveOrientedDigit rep d flip < 6 := by
  cases flip
  · exact valid_five_digit _ _
  · have h₁ : (ternaryLabel (fiveDigit rep (5 - d))).val = fiveDigit rep (5 - d) :=
      Nat.mod_eq_of_lt (valid_five_digit _ _)
    have h₂ : (ternaryLabel (fiveDigit rep 5)).val = fiveDigit rep 5 :=
      Nat.mod_eq_of_lt (valid_five_digit _ _)
    have h₃ : (ternaryLabel (inverseCode (fiveDigit rep 5))).val = inverseCode (fiveDigit rep 5) := by
      refine Nat.mod_eq_of_lt ?_
      simpa only [h₂] using valid_inverse_code (ternaryLabel (fiveDigit rep 5))
    simpa only [fiveOrientedDigit, Bool.true_eq, ite_true, h₁, h₃] using
      valid_serial_code (ternaryLabel (fiveDigit rep (5 - d)))
        (ternaryLabel (inverseCode (fiveDigit rep 5)))

/-- The checked orbit reconstruction transports all source Gram matrices. -/
private theorem checked_five_orbit_transport (n : ℕ) (h : checkFiveOrbit n = true) :
    ∃ (i : Fin 746) (p : Equiv.Perm (Fin 3)), ∀ j a b,
      ternaryShellGram (fiveCodedRule n) j a b =
        ternaryShellGram (fiveCodedRule (fiveTernaryCertificate i.val).1.val) j (p a) (p b) := by
  have hParts := Bool.and_eq_true_iff.mp h
  have hEntry : fiveOrbitEntry n % 8952 < 8952 := Nat.mod_lt _ (by decide)
  let i : Fin 746 := ⟨fiveOrbitEntry n % 8952 / 12, by omega⟩
  let p : Fin 6 := ⟨fiveOrbitEntry n / 2 % 6, Nat.mod_lt _ (by decide)⟩
  let rep := fiveOrbitEntry n / 8952
  have hRep : rep = (fiveTernaryCertificate i.val).1.val := eq_of_beq hParts.1
  let flip := fiveOrbitEntry n % 2 == 1
  let τ := if flip then normalizeTernaryRule (fiveCodedRule rep ∘ Fin.rev) else fiveCodedRule rep
  have hRule : fiveCodedRule n = conjugateTernaryRule (ternaryPermutation p) τ := by
    funext d
    have hd := (List.all_eq_true.mp hParts.2) d.val (List.mem_range.mpr d.isLt)
    have hEq : fiveDigit n d.val = fiveOrbitDigit (fiveOrbitEntry n) d.val := eq_of_beq hd
    unfold fiveCodedRule
    rw [hEq]
    change ternaryPermutation (ternaryLabel (serialCode
      (serialCode p.val (fiveOrientedDigit rep d.val flip)) (inverseCode p.val))) =
        conjugateTernaryRule (ternaryPermutation p) τ d
    let q := ternaryLabel (fiveOrientedDigit rep d.val flip)
    have hq : q.val = fiveOrientedDigit rep d.val flip :=
      Nat.mod_eq_of_lt (valid_five_oriented_digit _ _ _)
    have hInv : (ternaryLabel (inverseCode p.val)).val = inverseCode p.val :=
      Nat.mod_eq_of_lt (valid_inverse_code p)
    have hSerial : (ternaryLabel (serialCode p.val q.val)).val = serialCode p.val q.val :=
      Nat.mod_eq_of_lt (valid_serial_code p q)
    rw [← hq, ← hSerial, ← hInv, ternary_code_serial, ternary_code_serial,
      ternary_code_inverse, show ternaryPermutation q = τ d from five_oriented_digit_rule rep flip d]
    rfl
  refine ⟨i, ternaryPermutation p, fun j a b => ?_⟩
  rw [hRule, ternary_conjugate_rule_gram]
  have he : ternaryShellGram τ j = ternaryShellGram (fiveCodedRule rep) j := by
    dsimp only [τ]
    split
    · rw [normalize_ternary_rule_gram, five_reverse_rule_gram]
    · rfl
  rw [he, hRep]



/-- Exact five-bit Fourier shell table, used to keep the finite verifier small. -/
private def fiveKernelCoefficient : Fin 6 → Fin 6 → ℤ :=
  ![![1, 5, 10, 10, 5, 1], ![1, 3, 2, -2, -3, -1], ![1, 1, -2, -2, 1, 1],
    ![1, -1, -2, 2, 1, -1], ![1, -3, 2, 2, -3, 1], ![1, -5, 10, -10, 5, -1]]

/-- The finite table equals the general Krawtchouk formula at the six distances. -/
private theorem five_kernel_coefficient_eq (j d : Fin 6) :
    fiveKernelCoefficient j d = hammingKrawtchouk j d := by
  have h : ∀ j d : Fin 6, fiveKernelCoefficient j d = hammingKrawtchouk j d := by decide
  exact h j d

/-- The checked action table for the six small permutations. -/
private def ternaryAction : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]

/-- The finite action table implements the response permutation on each label. -/
private theorem ternary_action_eq (p : Fin 6) (a : Fin 3) :
    ternaryAction p a = ternaryPermutation p a := by
  have h : ∀ (p : Fin 6) (a : Fin 3), ternaryAction p a = ternaryPermutation p a := by decide
  exact h p a

/-- The computable five-bit integer block with the checked coefficient and permutation tables. -/
private def fiveFastBlock (n : ℕ) (j : Fin 6) (a b : Fin 3) : ℤ :=
  ∑ d : Fin 6, if ternaryAction (ternaryLabel (fiveDigit n d.val)) b = a then
    fiveKernelCoefficient j d else 0

/-- The faster block computation equals the actual integer response matrix entry. -/
private theorem five_fast_block_eq (n : ℕ) (j : Fin 6) (a b : Fin 3) :
    fiveFastBlock n j a b = permutationShellBlock (fiveCodedRule n) j a b := by
  simp only [fiveFastBlock, five_kernel_coefficient_eq, ternary_action_eq,
    fiveCodedRule, permutationShellBlock, Matrix.of_apply]
  rfl

/-- Computes a Gram matrix from the fast shell entries. -/
private def fiveFastGram (n : ℕ) (j : Fin 6) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun a b => ∑ d : Fin 3, fiveFastBlock n j d a * fiveFastBlock n j d b

/-- The certificate's Gram computation agrees with the physical query's block. -/
private theorem five_fast_gram_eq (n : ℕ) (j : Fin 6) :
    fiveFastGram n j = ternaryShellGram (fiveCodedRule n) j := by
  ext a b
  simp only [fiveFastGram, Matrix.of_apply, five_fast_block_eq, ternaryShellGram,
    Matrix.mul_apply, Matrix.transpose_apply]

/-- The strict comparison values for the source class and all competing classes. -/
private def fiveTernaryLimit (i : ℕ) : ℕ := if i = 0 then 1769458 else 1768717

/-- One representative and its positive integer tangent weights. -/
private abbrev FiveTangentData := Fin 7776 × (Fin 6 → ℕ)

/-- The integer residual of one computational five-bit tangent certificate. -/
private def fiveFastResidual (i : ℕ) (entry : FiveTangentData) : Matrix (Fin 3) (Fin 3) ℤ :=
  weightedTernaryResidual multiplicityFive entry.2 (fiveTernaryLimit i)
    (fiveFastGram entry.1.val)

/-- Boolean check for the positive tangent weights and exact leading minors. -/
private def checkFiveTangentEntry (i : ℕ) (entry : FiveTangentData) : Bool :=
  let q := entry.2
  let R := fiveFastResidual i entry
  (List.range 6).all (fun j => 0 < q ⟨j % 6, Nat.mod_lt _ (by decide)⟩) &&
    (0 < R 0 0) && (0 < R 0 0 * R 1 1 - R 0 1 ^ 2) &&
    (0 ≤ symmetricThreeDet (R 0 0) (R 0 1) (R 0 2) (R 1 1) (R 1 2) (R 2 2))

/-- Checks one representative using its own tangent table entry. -/
private def checkFiveTangent (i : ℕ) : Bool := checkFiveTangentEntry i (fiveTernaryCertificate i)

/-- Checks a tangent block by visiting each entry once. -/
private def checkFiveTangentBlock (b : ℕ) : Bool :=
  (((fiveTernaryTangentBlocks[b]!).toList).zipIdx (32 * b)).all
    (fun en => checkFiveTangentEntry en.2 en.1)

/-- The checked tangent values bound all normalized responses for that representative. -/
private theorem checked_five_tangent_upper (i : ℕ) (h : checkFiveTangent i = true)
    (ψ : Fin 3 → ℂ) (hψ : Normalized ψ) :
    permutationWalshScore (fiveCodedRule (fiveTernaryCertificate i).1.val) ψ ≤
      (fiveTernaryLimit i / (10000 : ℝ)) ^ 2 / 32768 := by
  let q := (fiveTernaryCertificate i).2
  let σ := fiveCodedRule (fiveTernaryCertificate i).1.val
  let R := fiveFastResidual i (fiveTernaryCertificate i)
  have hh :
      ((List.range 6).all (fun j => 0 < q ⟨j % 6, Nat.mod_lt _ (by decide)⟩) = true) ∧
        0 < R 0 0 ∧ 0 < R 0 0 * R 1 1 - R 0 1 ^ 2 ∧
        0 ≤ symmetricThreeDet (R 0 0) (R 0 1) (R 0 2) (R 1 1) (R 1 2) (R 2 2) := by
    simpa only [checkFiveTangent, checkFiveTangentEntry, Bool.and_eq_true_iff, decide_eq_true_eq, and_assoc] using h
  obtain ⟨hWeights, hA, hD, hDet⟩ := hh
  have hq (j : Fin 6) : 0 < q j := by
    have hm := (List.all_eq_true.mp hWeights) j.val (List.mem_range.mpr j.isLt)
    have hv : (⟨j.val % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = j :=
      Fin.ext (Nat.mod_eq_of_lt j.isLt)
    simpa only [hv, decide_eq_true_eq] using hm
  have hMin : PositiveTernaryMinors R := ⟨hA, hD, hDet⟩
  have hR : R = weightedTernaryResidual multiplicityFive q (fiveTernaryLimit i)
      (ternaryShellGram σ) := by
    unfold R fiveFastResidual
    congr 1
    funext j
    exact five_fast_gram_eq _ j
  rw [hR] at hMin
  exact five_ternary_upper_of_minors σ q (fiveTernaryLimit i) hq hMin ψ hψ



/-- A sequential block check proves the predicate at each actual array position. -/
private theorem verified_zip_index {A : Type*} (row : Array A)
    (start k : ℕ) (hk : k < row.size) (check : ℕ → A → Bool)
    (h : (row.toList.zipIdx start).all (fun en => check en.2 en.1) = true) :
    check (start + k) row[k] = true := by
  have hk' : k < row.toList.length := by simpa using hk
  have hm : (row[k], start + k) ∈ row.toList.zipIdx start := by
    apply List.mk_add_mem_zipIdx_iff_getElem?.2
    rw [List.getElem?_eq_getElem hk', Array.getElem_toList]
  exact (List.all_eq_true.mp h) _ hm

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
/-- Each orbit block has one entry per code in its interval. -/
private theorem five_orbit_block_size (b : Fin 18) :
    (fiveTernaryOrbitBlocks[b.val]!).size = 432 := by
  have h : ∀ b : Fin 18, (fiveTernaryOrbitBlocks[b.val]!).size = 432 := by decide
  exact h b

/-- The tangent blocks cover the 746 representatives, including the short last block. -/
private theorem five_tangent_block_size (b : Fin 24) :
    (fiveTernaryTangentBlocks[b.val]!).size = if b.val = 23 then 10 else 32 := by
  have h : ∀ b : Fin 24,
      (fiveTernaryTangentBlocks[b.val]!).size = if b.val = 23 then 10 else 32 := by decide
  exact h b

/-- A verified orbit table gives the certificate for every normalized rule. -/
private theorem five_orbits_valid_of_blocks (h : ∀ b : Fin 18, checkFiveOrbitBlock b.val = true)
    (i : ℕ) (hi : i < 7776) : checkFiveOrbit i = true := by
  let b : Fin 18 := ⟨i / 432, by omega⟩
  let row := fiveTernaryOrbitBlocks[b.val]!
  have hk : i % 432 < row.size := by
    change i % 432 < (fiveTernaryOrbitBlocks[b.val]!).size
    rw [five_orbit_block_size]
    exact Nat.mod_lt _ (by decide)
  have hh := verified_zip_index row (432 * b.val) (i % 432) hk checkFiveOrbitEntry (h b)
  have hs : (432 * b.val + i % 432) = i := Nat.div_add_mod i 432
  rw [hs] at hh
  change checkFiveOrbitEntry i row[i % 432]! = true
  rw [getElem!_pos row (i % 432) hk]
  exact hh

/-- A verified tangent table bounds every representative. -/
private theorem five_tangents_valid_of_blocks (h : ∀ b : Fin 24, checkFiveTangentBlock b.val = true)
    (i : ℕ) (hi : i < 746) : checkFiveTangent i = true := by
  let b : Fin 24 := ⟨i / 32, by omega⟩
  let row := fiveTernaryTangentBlocks[b.val]!
  have hk : i % 32 < row.size := by
    change i % 32 < (fiveTernaryTangentBlocks[b.val]!).size
    rw [five_tangent_block_size]
    change i % 32 < if i / 32 = 23 then 10 else 32
    split <;> omega
  have hh := verified_zip_index row (32 * b.val) (i % 32) hk checkFiveTangentEntry (h b)
  have hs : (32 * b.val + i % 32) = i := Nat.div_add_mod i 32
  rw [hs] at hh
  change checkFiveTangentEntry i row[i % 32]! = true
  rw [getElem!_pos row (i % 32) hk]
  exact hh



/-- The normalized five-bit rule reduces to one verified representative with permuted input. -/
private theorem five_ternary_rep_score_transport
    (hOrbit : ∀ n : ℕ, n < 7776 → checkFiveOrbit n = true)
    (σ : Fin 6 → Equiv.Perm (Fin 3)) (ψ : Fin 3 → ℂ) (hψ : Normalized ψ) :
    ∃ (i : Fin 746) (φ : Fin 3 → ℂ), Normalized φ ∧
      permutationWalshScore σ ψ =
        permutationWalshScore (fiveCodedRule (fiveTernaryCertificate i.val).1.val) φ := by
  obtain ⟨n, hn, hCode⟩ := normalized_five_rule_coded σ
  obtain ⟨i, p, hp⟩ := checked_five_orbit_transport n (hOrbit n hn)
  refine ⟨i, ψ ∘ p.symm, normalized_ternary_reindex _ hψ, ?_⟩
  apply ternary_score_of_gram_reindex σ _ _
  intro j a b
  rw [← normalize_ternary_rule_gram σ j, hCode]
  exact hp j a b

/-- The checked global bound in the normalized Eq. (5.3) model. -/
private theorem five_ternary_projective_upper_of_checks
    (hOrbit : ∀ n : ℕ, n < 7776 → checkFiveOrbit n = true)
    (hTangent : ∀ i : ℕ, i < 746 → checkFiveTangent i = true)
    (σ : Fin 6 → Equiv.Perm (Fin 3)) (ψ : Fin 3 → ℂ) (hψ : Normalized ψ)
    (U : Matrix (Word 5 × Fin 3) (Word 5 × Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup _ _) :
    permutationReadoutSuccess σ ψ U < 1911 / 2000 := by
  have h := (five_bit_permutation_readout_optimal σ ψ).1 U hU
  obtain ⟨i, φ, hφ, he⟩ := five_ternary_rep_score_transport hOrbit σ ψ hψ
  rw [he] at h
  refine (h.trans (checked_five_tangent_upper i.val (hTangent i.val i.isLt) φ hφ)).trans_lt ?_
  by_cases hi : i.val = 0 <;> norm_num [fiveTernaryLimit, hi]

/-- The checked orbit and tangent certificates imply the printed five-bit rule dominates
every candidate strategy after optimizing its response and final unitary. -/
private theorem five_ternary_printed_dominates_of_checks
    (hOrbit : ∀ n : ℕ, n < 7776 → checkFiveOrbit n = true)
    (hTangent : ∀ i : ℕ, i < 746 → checkFiveTangent i = true)
    (σ : Fin 6 → Equiv.Perm (Fin 3)) (ψ : Fin 3 → ℂ) (hψ : Normalized ψ)
    (U : Matrix (Word 5 × Fin 3) (Word 5 × Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup _ _) :
    ∃ (φ : Fin 3 → ℂ) (V : Matrix (Word 5 × Fin 3) (Word 5 × Fin 3) ℂ),
      Normalized φ ∧ V ∈ Matrix.unitaryGroup _ _ ∧
      permutationReadoutSuccess σ ψ U ≤ permutationReadoutSuccess fiveBitPrintedTernaryRule φ V := by
  have hOpt := (five_bit_permutation_readout_optimal σ ψ).1 U hU
  obtain ⟨i, φ, hφ, he⟩ := five_ternary_rep_score_transport hOrbit σ ψ hψ
  rw [he] at hOpt
  by_cases hi : i.val = 0
  · rw [hi, five_representative_zero] at hOpt
    obtain ⟨V, hV, hr⟩ := (five_bit_permutation_readout_optimal fiveBitPrintedTernaryRule φ).2
    exact ⟨φ, V, hφ, hV, hOpt.trans_eq hr.symm⟩
  · have h := checked_five_tangent_upper i.val (hTangent i.val i.isLt) φ hφ
    have hNum : (fiveTernaryLimit i.val / (10000 : ℝ)) ^ 2 / 32768 < 9547 / 10000 := by
      norm_num [fiveTernaryLimit, hi]
    obtain ⟨V, hV, hr⟩ := five_bit_ternary_replacement_attains
    exact ⟨fiveBitTernaryWitness, V, five_bit_ternary_witness_normalized, hV,
      ((hOpt.trans h).trans_lt (hNum.trans hr)).le⟩

/-- The fixed-rule score attains its maximum on the compact unit response sphere. -/
private theorem ternary_walsh_max_on_sphere {n : ℕ} (σ : Fin (n + 1) → Equiv.Perm (Fin 3)) :
    ∃ φ : Fin 3 → ℂ, Normalized φ ∧ ∀ ψ : Fin 3 → ℂ, Normalized ψ →
      permutationWalshScore σ ψ ≤ permutationWalshScore σ φ := by
  let E := EuclideanSpace ℂ (Fin 3)
  have norm_iff (x : E) : Normalized (WithLp.ofLp x) ↔ x ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    unfold Normalized
    rw [← show ‖x‖ ^ 2 = ∑ i, ‖(WithLp.ofLp x) i‖ ^ 2 from EuclideanSpace.norm_sq_eq _]
    simpa only [one_pow] using (sq_eq_sq₀ (norm_nonneg x) (by norm_num : (0 : ℝ) ≤ 1))
  have hn : (Metric.sphere (0 : E) 1).Nonempty :=
    ⟨WithLp.toLp 2 (Ket (0 : Fin 3)), (norm_iff _).1 (normalized_ket _)⟩
  obtain ⟨x, hx, hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn hn
    (ternary_walsh_score_continuous σ).continuousOn
  exact ⟨WithLp.ofLp x, (norm_iff x).2 hx, fun ψ hψ =>
    hmax ((norm_iff (WithLp.toLp 2 ψ)).1 hψ)⟩

/-- The fixed-response optimum and compactness turn the checked uniform bound and
dominance into attainment by a single response and unitary. -/
private theorem five_ternary_global_optimum_of_checks
    (hOrbit : ∀ n : ℕ, n < 7776 → checkFiveOrbit n = true)
    (hTangent : ∀ i : ℕ, i < 746 → checkFiveTangent i = true) :
    ∃ (φ : Fin 3 → ℂ) (V : Matrix (Word 5 × Fin 3) (Word 5 × Fin 3) ℂ),
      Normalized φ ∧ V ∈ Matrix.unitaryGroup _ _ ∧
      9547 / 10000 < permutationReadoutSuccess fiveBitPrintedTernaryRule φ V ∧
      permutationReadoutSuccess fiveBitPrintedTernaryRule φ V < 1911 / 2000 ∧
      ∀ (σ : Fin 6 → Equiv.Perm (Fin 3)) (ψ : Fin 3 → ℂ),
        Normalized ψ → ∀ (U : Matrix (Word 5 × Fin 3) (Word 5 × Fin 3) ℂ),
          U ∈ Matrix.unitaryGroup _ _ →
          permutationReadoutSuccess σ ψ U ≤
            permutationReadoutSuccess fiveBitPrintedTernaryRule φ V := by
  obtain ⟨φ, hφ, hmax⟩ := ternary_walsh_max_on_sphere fiveBitPrintedTernaryRule
  obtain ⟨V, hV, he⟩ := (five_bit_permutation_readout_optimal fiveBitPrintedTernaryRule φ).2
  refine ⟨φ, V, hφ, hV, ?_,
    five_ternary_projective_upper_of_checks hOrbit hTangent _ φ hφ V hV, ?_⟩
  · rw [he]
    exact five_bit_witness_walsh_lower.trans_le (hmax _ five_bit_ternary_witness_normalized)
  intro σ ψ hψ U hU
  obtain ⟨η, T, hη, hT, hDom⟩ := five_ternary_printed_dominates_of_checks hOrbit hTangent σ ψ hψ U hU
  rw [he]
  exact hDom.trans (((five_bit_permutation_readout_optimal _ η).1 T hT).trans (hmax η hη))


set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit orbit certificate block starting at index 0. -/
private theorem checked_five_orbit_block_0 :
    checkFiveOrbitBlock 0 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit orbit certificate block starting at index 432. -/
private theorem checked_five_orbit_block_1 :
    checkFiveOrbitBlock 1 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit orbit certificate block starting at index 864. -/
private theorem checked_five_orbit_block_2 :
    checkFiveOrbitBlock 2 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit orbit certificate block starting at index 1296. -/
private theorem checked_five_orbit_block_3 :
    checkFiveOrbitBlock 3 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit orbit certificate block starting at index 1728. -/
private theorem checked_five_orbit_block_4 :
    checkFiveOrbitBlock 4 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit orbit certificate block starting at index 2160. -/
private theorem checked_five_orbit_block_5 :
    checkFiveOrbitBlock 5 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit orbit certificate block starting at index 2592. -/
private theorem checked_five_orbit_block_6 :
    checkFiveOrbitBlock 6 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit orbit certificate block starting at index 3024. -/
private theorem checked_five_orbit_block_7 :
    checkFiveOrbitBlock 7 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit orbit certificate block starting at index 3456. -/
private theorem checked_five_orbit_block_8 :
    checkFiveOrbitBlock 8 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit orbit certificate block starting at index 3888. -/
private theorem checked_five_orbit_block_9 :
    checkFiveOrbitBlock 9 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit orbit certificate block starting at index 4320. -/
private theorem checked_five_orbit_block_10 :
    checkFiveOrbitBlock 10 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit orbit certificate block starting at index 4752. -/
private theorem checked_five_orbit_block_11 :
    checkFiveOrbitBlock 11 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit orbit certificate block starting at index 5184. -/
private theorem checked_five_orbit_block_12 :
    checkFiveOrbitBlock 12 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit orbit certificate block starting at index 5616. -/
private theorem checked_five_orbit_block_13 :
    checkFiveOrbitBlock 13 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit orbit certificate block starting at index 6048. -/
private theorem checked_five_orbit_block_14 :
    checkFiveOrbitBlock 14 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit orbit certificate block starting at index 6480. -/
private theorem checked_five_orbit_block_15 :
    checkFiveOrbitBlock 15 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit orbit certificate block starting at index 6912. -/
private theorem checked_five_orbit_block_16 :
    checkFiveOrbitBlock 16 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit orbit certificate block starting at index 7344. -/
private theorem checked_five_orbit_block_17 :
    checkFiveOrbitBlock 17 = true := by decide

/-- Every orbit block passes its exact integer check. -/
private theorem all_five_orbit_blocks (b : Fin 18) : checkFiveOrbitBlock b.val = true := by
  fin_cases b
  · exact checked_five_orbit_block_0
  · exact checked_five_orbit_block_1
  · exact checked_five_orbit_block_2
  · exact checked_five_orbit_block_3
  · exact checked_five_orbit_block_4
  · exact checked_five_orbit_block_5
  · exact checked_five_orbit_block_6
  · exact checked_five_orbit_block_7
  · exact checked_five_orbit_block_8
  · exact checked_five_orbit_block_9
  · exact checked_five_orbit_block_10
  · exact checked_five_orbit_block_11
  · exact checked_five_orbit_block_12
  · exact checked_five_orbit_block_13
  · exact checked_five_orbit_block_14
  · exact checked_five_orbit_block_15
  · exact checked_five_orbit_block_16
  · exact checked_five_orbit_block_17

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit tangent certificate block starting at index 0. -/
private theorem checked_five_tangent_block_0 :
    checkFiveTangentBlock 0 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit tangent certificate block starting at index 32. -/
private theorem checked_five_tangent_block_1 :
    checkFiveTangentBlock 1 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit tangent certificate block starting at index 64. -/
private theorem checked_five_tangent_block_2 :
    checkFiveTangentBlock 2 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit tangent certificate block starting at index 96. -/
private theorem checked_five_tangent_block_3 :
    checkFiveTangentBlock 3 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit tangent certificate block starting at index 128. -/
private theorem checked_five_tangent_block_4 :
    checkFiveTangentBlock 4 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit tangent certificate block starting at index 160. -/
private theorem checked_five_tangent_block_5 :
    checkFiveTangentBlock 5 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit tangent certificate block starting at index 192. -/
private theorem checked_five_tangent_block_6 :
    checkFiveTangentBlock 6 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit tangent certificate block starting at index 224. -/
private theorem checked_five_tangent_block_7 :
    checkFiveTangentBlock 7 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit tangent certificate block starting at index 256. -/
private theorem checked_five_tangent_block_8 :
    checkFiveTangentBlock 8 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit tangent certificate block starting at index 288. -/
private theorem checked_five_tangent_block_9 :
    checkFiveTangentBlock 9 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit tangent certificate block starting at index 320. -/
private theorem checked_five_tangent_block_10 :
    checkFiveTangentBlock 10 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit tangent certificate block starting at index 352. -/
private theorem checked_five_tangent_block_11 :
    checkFiveTangentBlock 11 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit tangent certificate block starting at index 384. -/
private theorem checked_five_tangent_block_12 :
    checkFiveTangentBlock 12 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit tangent certificate block starting at index 416. -/
private theorem checked_five_tangent_block_13 :
    checkFiveTangentBlock 13 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit tangent certificate block starting at index 448. -/
private theorem checked_five_tangent_block_14 :
    checkFiveTangentBlock 14 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit tangent certificate block starting at index 480. -/
private theorem checked_five_tangent_block_15 :
    checkFiveTangentBlock 15 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit tangent certificate block starting at index 512. -/
private theorem checked_five_tangent_block_16 :
    checkFiveTangentBlock 16 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit tangent certificate block starting at index 544. -/
private theorem checked_five_tangent_block_17 :
    checkFiveTangentBlock 17 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit tangent certificate block starting at index 576. -/
private theorem checked_five_tangent_block_18 :
    checkFiveTangentBlock 18 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit tangent certificate block starting at index 608. -/
private theorem checked_five_tangent_block_19 :
    checkFiveTangentBlock 19 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit tangent certificate block starting at index 640. -/
private theorem checked_five_tangent_block_20 :
    checkFiveTangentBlock 20 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit tangent certificate block starting at index 672. -/
private theorem checked_five_tangent_block_21 :
    checkFiveTangentBlock 21 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit tangent certificate block starting at index 704. -/
private theorem checked_five_tangent_block_22 :
    checkFiveTangentBlock 22 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
/-- Checks the five-bit tangent certificate block starting at index 736. -/
private theorem checked_five_tangent_block_23 :
    checkFiveTangentBlock 23 = true := by decide

/-- Every tangent block passes its exact integer check. -/
private theorem all_five_tangent_blocks (b : Fin 24) : checkFiveTangentBlock b.val = true := by
  fin_cases b
  · exact checked_five_tangent_block_0
  · exact checked_five_tangent_block_1
  · exact checked_five_tangent_block_2
  · exact checked_five_tangent_block_3
  · exact checked_five_tangent_block_4
  · exact checked_five_tangent_block_5
  · exact checked_five_tangent_block_6
  · exact checked_five_tangent_block_7
  · exact checked_five_tangent_block_8
  · exact checked_five_tangent_block_9
  · exact checked_five_tangent_block_10
  · exact checked_five_tangent_block_11
  · exact checked_five_tangent_block_12
  · exact checked_five_tangent_block_13
  · exact checked_five_tangent_block_14
  · exact checked_five_tangent_block_15
  · exact checked_five_tangent_block_16
  · exact checked_five_tangent_block_17
  · exact checked_five_tangent_block_18
  · exact checked_five_tangent_block_19
  · exact checked_five_tangent_block_20
  · exact checked_five_tangent_block_21
  · exact checked_five_tangent_block_22
  · exact checked_five_tangent_block_23


/-- The source model's global upper bound, over all distance permutations and normalized
complex response states with a final unitary and data-label readout. -/
theorem five_bit_ternary_projective_upper
    (σ : Fin 6 → Equiv.Perm (Fin 3)) (ψ : Fin 3 → ℂ) (hψ : Normalized ψ)
    (U : Matrix (Word 5 × Fin 3) (Word 5 × Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup _ _) :
    permutationReadoutSuccess σ ψ U < 1911 / 2000 :=
  five_ternary_projective_upper_of_checks (five_orbits_valid_of_blocks all_five_orbit_blocks)
    (five_tangents_valid_of_blocks all_five_tangent_blocks) σ ψ hψ U hU

/-- The printed five-bit ternary permutation rule in [MeyerPommersheim2009], §6, attains
a global maximum over all distance rules, normalized complex responses, and final
unitaries. Its uniform-prior success is strictly between 0.9547 and 0.9555. -/
theorem five_bit_ternary_printed_global_maximum :
    ∃ (φ : Fin 3 → ℂ) (V : Matrix (Word 5 × Fin 3) (Word 5 × Fin 3) ℂ),
      Normalized φ ∧ V ∈ Matrix.unitaryGroup _ _ ∧
      9547 / 10000 < permutationReadoutSuccess fiveBitPrintedTernaryRule φ V ∧
      permutationReadoutSuccess fiveBitPrintedTernaryRule φ V < 1911 / 2000 ∧
      ∀ (σ : Fin 6 → Equiv.Perm (Fin 3)) (ψ : Fin 3 → ℂ),
        Normalized ψ → ∀ (U : Matrix (Word 5 × Fin 3) (Word 5 × Fin 3) ℂ),
          U ∈ Matrix.unitaryGroup _ _ →
          permutationReadoutSuccess σ ψ U ≤
            permutationReadoutSuccess fiveBitPrintedTernaryRule φ V :=
  five_ternary_global_optimum_of_checks (five_orbits_valid_of_blocks all_five_orbit_blocks)
    (five_tangents_valid_of_blocks all_five_tangent_blocks)

/-- The product-indexed query column has unit squared norm for a normalized response. -/
private theorem permutation_query_column_normalized {n r : ℕ}
    (σ : Fin (n + 1) → Equiv.Perm (Fin r)) (ψ : Fin r → ℂ) (hψ : Normalized ψ)
    (a : Word n) :
    (∑ p : Word n × Fin r, ‖permutationQueryMatrix σ ψ p a‖ ^ 2) = 1 := by
  unfold Normalized at hψ
  rw [Fintype.sum_prod_type' (fun x b => ‖permutationQueryMatrix σ ψ (x, b) a‖ ^ 2)]
  have hresp (x : Word n) : (∑ b : Fin r,
      ‖permutationQueryMatrix σ ψ (x, b) a‖ ^ 2) = 1 / (2 : ℝ) ^ n := by
    change (∑ b : Fin r, ‖walshScale n * ψ ((σ (hammingShell (a + x))).symm b)‖ ^ 2) = _
    simp only [norm_mul, mul_pow, ← Finset.mul_sum]
    rw [Equiv.sum_comp (σ (hammingShell (a + x))).symm (fun b => ‖ψ b‖ ^ 2), hψ,
      mul_one, walsh_scale_norm_sq]
  simp only [hresp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card (Word n) : ℝ) = (2 : ℝ) ^ n := by
    have h := natCard_word n
    rw [Nat.card_eq_fintype_card] at h
    exact_mod_cast h
  rw [hc]
  have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hne]

/-- Source readout probabilities are bounded by one. -/
theorem permutation_readout_success_le_one {n r : ℕ}
    (σ : Fin (n + 1) → Equiv.Perm (Fin r)) (ψ : Fin r → ℂ) (hψ : Normalized ψ)
    (U : Matrix (Word n × Fin r) (Word n × Fin r) ℂ)
    (hU : U ∈ Matrix.unitaryGroup _ _) : permutationReadoutSuccess σ ψ U ≤ 1 := by
  let B := permutationQueryMatrix σ ψ
  let C := U * B
  have hU' : Uᴴ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hU
    rwa [Matrix.star_eq_conjTranspose] at h
  have hG : Cᴴ * C = Bᴴ * B := by
    simp only [C, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U B, hU', Matrix.one_mul]
  have hcol (a : Word n) : (∑ p : Word n × Fin r, ‖C p a‖ ^ 2) = 1 := by
    calc
      _ = ‖(WithLp.toLp 2 (fun p => C p a) : EuclideanSpace ℂ (Word n × Fin r))‖ ^ 2 :=
        (EuclideanSpace.norm_sq_eq _).symm
      _ = ((Cᴴ * C) a a).re := col_norm_sq_eq_gram C a
      _ = 1 := by
        rw [hG, ← col_norm_sq_eq_gram B a, EuclideanSpace.norm_sq_eq]
        exact permutation_query_column_normalized σ ψ hψ a
  have hslice (a : Word n) : (∑ b : Fin r, ‖C (a, b) a‖ ^ 2) ≤ 1 := by
    rw [← hcol a, Fintype.sum_prod_type' (fun x b => ‖C (x, b) a‖ ^ 2)]
    apply Finset.single_le_sum (fun x _ => Finset.sum_nonneg fun b _ => sq_nonneg (‖C (x, b) a‖))
    exact Finset.mem_univ a
  have hc : (Fintype.card (Word n) : ℝ) = (2 : ℝ) ^ n := by
    have h := natCard_word n
    rw [Nat.card_eq_fintype_card] at h
    exact_mod_cast h
  unfold permutationReadoutSuccess
  change (1 / (2 : ℝ) ^ n) * (∑ p : Word n × Fin r, ‖C p p.1‖ ^ 2) ≤ 1
  rw [Fintype.sum_prod_type' (fun x b => ‖C (x, b) x‖ ^ 2)]
  have hs : (∑ a : Word n, ∑ b : Fin r, ‖C (a,b) a‖ ^ 2) ≤ ∑ _a : Word n, (1 : ℝ) :=
    Finset.sum_le_sum (fun a _ => hslice a)
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hc]
  field_simp [show (2 : ℝ) ^ n ≠ 0 by positivity]

/-- Any strategy can be embedded into a larger answer register. The oracle fixes the
unused response labels, and the final unitary is extended by the identity on the
orthogonal complement. -/
theorem permutation_readout_response_embedding {n r s : ℕ} (hrs : r ≤ s)
    (σ : Fin (n + 1) → Equiv.Perm (Fin r)) (ψ : Fin r → ℂ) (hψ : Normalized ψ)
    (U : Matrix (Word n × Fin r) (Word n × Fin r) ℂ)
    (hU : U ∈ Matrix.unitaryGroup _ _) :
    ∃ (τ : Fin (n + 1) → Equiv.Perm (Fin s)) (φ : Fin s → ℂ)
      (V : Matrix (Word n × Fin s) (Word n × Fin s) ℂ),
      Normalized φ ∧ V ∈ Matrix.unitaryGroup _ _ ∧
      permutationReadoutSuccess τ φ V = permutationReadoutSuccess σ ψ U := by
  let jr : Fin r ⊕ Fin (s - r) ≃ Fin s :=
    finSumFinEquiv.trans (finCongr (by omega : r + (s - r) = s))
  let jr' : ((Word n × Fin r) ⊕ (Word n × Fin (s - r))) ≃ Word n × Fin s :=
    (Equiv.prodSumDistrib (Word n) (Fin r) (Fin (s - r))).symm.trans
      (Equiv.prodCongr (Equiv.refl _) jr)
  have hi (x : Word n) (b : Fin r) : jr' (Sum.inl (x, b)) = (x, jr (Sum.inl b)) := rfl
  have ho (x : Word n) (b : Fin (s - r)) :
      jr' (Sum.inr (x, b)) = (x, jr (Sum.inr b)) := rfl
  let τ (d : Fin (n + 1)) := jr.symm.trans (((σ d).sumCongr (Equiv.refl _)).trans jr)
  let φ (b : Fin s) := Sum.elim ψ (fun _ => (0 : ℂ)) (jr.symm b)
  let U₀ : Matrix ((Word n × Fin r) ⊕ (Word n × Fin (s - r)))
      ((Word n × Fin r) ⊕ (Word n × Fin (s - r))) ℂ :=
    fromBlocks U 0 0 1
  let V := U₀.submatrix jr'.symm jr'.symm
  have hφ : Normalized φ := by
    unfold Normalized at hψ ⊢
    rw [← Equiv.sum_comp jr (fun b => ‖φ b‖ ^ 2), Fintype.sum_sum_type]
    simpa [φ] using hψ
  have hU' : Uᴴ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hU
    rwa [Matrix.star_eq_conjTranspose] at h
  have hU₀ : U₀ᴴ * U₀ = 1 := by
    simp only [U₀, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      Matrix.conjTranspose_zero, Matrix.conjTranspose_one, hU', Matrix.mul_zero,
      Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add, Matrix.fromBlocks_one]
  have hV : V ∈ Matrix.unitaryGroup (Word n × Fin s) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    change (U₀.submatrix jr'.symm jr'.symm)ᴴ * U₀.submatrix jr'.symm jr'.symm = 1
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hU₀,
      Matrix.submatrix_one_equiv]
  let B := permutationQueryMatrix σ ψ
  let B' := permutationQueryMatrix τ φ
  have hB₁ (p : Word n × Fin r) (a : Word n) : B' (jr' (Sum.inl p)) a = B p a := by
    rcases p with ⟨x, b⟩
    rw [hi]
    change walshScale n * φ ((τ (hammingShell (a + x))).symm (jr (Sum.inl b))) =
      walshScale n * ψ ((σ (hammingShell (a + x))).symm b)
    simp [τ, φ]
  have hB₂ (p : Word n × Fin (s - r)) (a : Word n) : B' (jr' (Sum.inr p)) a = 0 := by
    rcases p with ⟨x, b⟩
    rw [ho]
    change walshScale n * φ ((τ (hammingShell (a + x))).symm (jr (Sum.inr b))) = 0
    simp [τ, φ]
  have hVapp (p q : (Word n × Fin r) ⊕ (Word n × Fin (s - r))) :
      V (jr' p) (jr' q) = U₀ p q := by
    simp only [V, Matrix.submatrix_apply, jr'.symm_apply_apply]
  have hMul (p : (Word n × Fin r) ⊕ (Word n × Fin (s - r))) (a : Word n) :
      (V * B') (jr' p) a = ∑ q, U₀ p q * B' (jr' q) a := by
    rw [Matrix.mul_apply, ← Equiv.sum_comp jr' (fun q => V (jr' p) q * B' q a)]
    simp only [hVapp]
  have hOut₁ (p : Word n × Fin r) (a : Word n) :
      (V * B') (jr' (Sum.inl p)) a = (U * B) p a := by
    rw [hMul, Fintype.sum_sum_type]
    simp only [hB₁, hB₂, U₀, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      mul_zero, Finset.sum_const_zero, add_zero, Matrix.mul_apply]
  have hOut₂ (p : Word n × Fin (s - r)) (a : Word n) :
      (V * B') (jr' (Sum.inr p)) a = 0 := by
    rw [hMul, Fintype.sum_sum_type]
    simp only [hB₂, U₀, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero]
  refine ⟨τ, φ, V, hφ, hV, ?_⟩
  unfold permutationReadoutSuccess
  change (1 / (2 : ℝ) ^ n) * (∑ p : Word n × Fin s, ‖(V * B') p p.1‖ ^ 2) =
    (1 / (2 : ℝ) ^ n) * (∑ p : Word n × Fin r, ‖(U * B) p p.1‖ ^ 2)
  rw [← Equiv.sum_comp jr' (fun p => ‖(V * B') p p.1‖ ^ 2), Fintype.sum_sum_type]
  simp_rw [hOut₁, hOut₂]
  have hfirst (p : Word n × Fin r) : (jr' (Sum.inl p)).1 = p.1 := by
    rcases p with ⟨x,b⟩
    rw [hi]
  simp [hfirst]

/-- The set of attainable probabilities of the normalized model in Eq. (5.3). -/
def permutationReadoutValues (n r : ℕ) : Set ℝ :=
  {p | ∃ (σ : Fin (n + 1) → Equiv.Perm (Fin r)) (ψ : Fin r → ℂ)
    (U : Matrix (Word n × Fin r) (Word n × Fin r) ℂ),
    Normalized ψ ∧ U ∈ Matrix.unitaryGroup _ _ ∧ permutationReadoutSuccess σ ψ U = p}

/-- The optimal value of the source strategy set. -/
noncomputable def permutationReadoutOptimum (n r : ℕ) : ℝ :=
  sSup (permutationReadoutValues n r)

/-- There is at least one admissible strategy for every positive response dimension. -/
private theorem permutation_readout_values_nonempty (n r : ℕ) [NeZero r] :
    (permutationReadoutValues n r).Nonempty :=
  ⟨_, fun _ => Equiv.refl _, Ket 0, 1, normalized_ket _, Submonoid.one_mem _, rfl⟩

/-- The attainable strategy set is uniformly bounded by one. -/
private theorem permutation_readout_values_bddAbove (n r : ℕ) :
    BddAbove (permutationReadoutValues n r) := by
  refine ⟨1, ?_⟩
  rintro p ⟨σ, ψ, U, hψ, hU, rfl⟩
  exact permutation_readout_success_le_one σ ψ hψ U hU

/-- Increasing the response dimension cannot decrease the optimal success, as stated
in [MeyerPommersheim2009], §7, p. 13. -/
theorem permutation_readout_optimum_monotone {n r s : ℕ} [NeZero r] (hrs : r ≤ s) :
    permutationReadoutOptimum n r ≤ permutationReadoutOptimum n s := by
  apply csSup_le_csSup (permutation_readout_values_bddAbove n s)
    (permutation_readout_values_nonempty n r)
  rintro p ⟨σ, ψ, U, hψ, hU, rfl⟩
  exact permutation_readout_response_embedding hrs σ ψ hψ U hU


open Qatlib.Foundations.PureStateMath (TensorGate tensorGate_unitary permMatrix permMatrix_unitary
  diagonal_mem_unitaryGroup)

/-- The binary rule in Algorithm A swaps precisely on the second distance bit. -/
def hammingSecondBitRule (n : ℕ) (d : Fin (n + 1)) : Equiv.Perm (Fin 2) :=
  if b1 d.val = 1 then Equiv.swap 0 1 else Equiv.refl _

/-- The antisymmetric binary response in consecutive labels. -/
noncomputable def binaryMinusResponse : Fin 2 → ℂ :=
  let q : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  ![q, -q]

/-- The binary minus response has unit squared mass. -/
private theorem binary_minus_response_normalized : Normalized binaryMinusResponse := by
  have hs : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ ^ 2 = 1 / 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num), one_div]
  unfold Normalized
  simp only [Fin.sum_univ_two, binaryMinusResponse, Matrix.cons_val_zero,
    Matrix.cons_val_one, norm_neg, hs]
  norm_num

/-- Algorithm A's permutation contributes precisely the printed distance phase. -/
private theorem binary_second_bit_response_phase {n : ℕ} (d : Fin (n + 1)) (b : Fin 2) :
    binaryMinusResponse ((hammingSecondBitRule n d).symm b) =
      (-1 : ℂ) ^ b1 d.val * binaryMinusResponse b := by
  have hh : b1 d.val < 2 := Nat.mod_lt _ (by decide)
  interval_cases h : b1 d.val
  · simp [hammingSecondBitRule, h]
  · fin_cases b <;>
      simp [hammingSecondBitRule, h, binaryMinusResponse]

/-- The product of the two normalized Walsh scale factors. -/
private theorem walsh_scale_mul_self (n : ℕ) :
    walshScale n * walshScale n = ((2 : ℂ) ^ n)⁻¹ := by
  rw [← pow_two, walshScale, inv_pow, ← Complex.ofReal_pow,
    Real.sq_sqrt (by positivity), Complex.ofReal_pow, Complex.ofReal_ofNat]

/-- The data output unitary of Algorithm A after commuting its weight phase through
the query, so the query itself starts in the equal data superposition of Eq. (5.3). -/
noncomputable def hammingEvenDataReadout (n : ℕ) : Matrix (Word n) (Word n) ℂ :=
  walshGate n * permMatrix (hatX (n := n)) * weightPhase n

/-- The three operations of Algorithm A's data readout are unitary at even word length. -/
private theorem hamming_even_data_readout_unitary {n : ℕ} (hn : Even n) :
    hammingEvenDataReadout n ∈ Matrix.unitaryGroup (Word n) ℂ := by
  have hw : weightPhase n ∈ Matrix.unitaryGroup (Word n) ℂ := by
    apply diagonal_mem_unitaryGroup
    intro x
    simp [norm_pow]
  have hP := permMatrix_unitary (hatX_hatX_of_even hn)
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (walshGate_unitary n) hP) hw

/-- The explicit data readout entry contains the parity-dependent permutation and weight phase. -/
private theorem hamming_even_data_readout_entry {n : ℕ} (y x : Word n) :
    hammingEvenDataReadout n y x =
      walshGate n y (hatX x) * (-1 : ℂ) ^ b1 (wt x) := by
  unfold hammingEvenDataReadout weightPhase
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  simp only [permMatrix, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Algorithm A has the source amplitude in the exact Eq. (5.3) query and readout model. -/
private theorem hamming_even_source_readout_entry {n : ℕ} (hn : Even n)
    (a y : Word n) (b : Fin 2) :
    (TensorGate (hammingEvenDataReadout n) (1 : Matrix (Fin 2) (Fin 2) ℂ) *
      permutationQueryMatrix (hammingSecondBitRule n) binaryMinusResponse) (y, b) a =
      algNormAmp a y * binaryMinusResponse b := by
  let F := hammingEvenDataReadout n
  let U := TensorGate F (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let B := permutationQueryMatrix (hammingSecondBitRule n) binaryMinusResponse
  change (U * B) (y, b) a = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type' (fun x c => U (y, b) (x, c) * B (x,c) a)]
  have hu (x : Word n) (c : Fin 2) :
      U (y, b) (x, c) = if c = b then F y x else 0 := by
    simp [U, TensorGate, Matrix.one_apply, mul_ite, eq_comm]
  have hB (x : Word n) :
      B (x, b) a = walshScale n * ((-1 : ℂ) ^ b1 (dist a x) * binaryMinusResponse b) := by
    rw [show B (x,b) a = _ from permutation_query_matrix_entry _ _ a x b,
      binary_second_bit_response_phase]
  simp_rw [hu, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, hB, hamming_even_data_readout_entry, F]
  let e : Equiv.Perm (Word n) := Function.Involutive.toPerm hatX (hatX_hatX_of_even hn)
  let fn (x : Word n) := walshGate n y (hatX x) * (-1 : ℂ) ^ b1 (wt x) *
    (walshScale n * ((-1 : ℂ) ^ b1 (dist a x) * binaryMinusResponse b))
  change (∑ x, fn x) = _
  rw [← Equiv.sum_comp e fn]
  have he (x : Word n) : e x = hatX x := rfl
  simp only [fn, he, hatX_hatX_of_even hn, walshGate, Matrix.of_apply, algNormAmp, algAmp,
    Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [pow_add, ← walsh_scale_mul_self]
  have hs : dot y x = dot x y := by
    simp only [dot, mul_comm]
  rw [hs]
  ring

/-- Algorithm A attains probability one using the original binary permutation model and
the physical final unitary in Eq. (5.3). -/
theorem hamming_even_binary_readout_attains_one {n : ℕ} (hn : Even n) :
    ∃ (U : Matrix (Word n × Fin 2) (Word n × Fin 2) ℂ), U ∈ Matrix.unitaryGroup _ _ ∧
      permutationReadoutSuccess (hammingSecondBitRule n) binaryMinusResponse U = 1 := by
  let U := TensorGate (hammingEvenDataReadout n) (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hU : U ∈ Matrix.unitaryGroup _ _ :=
    tensorGate_unitary (hamming_even_data_readout_unitary hn) (Submonoid.one_mem _)
  refine ⟨U, hU, ?_⟩
  unfold permutationReadoutSuccess
  rw [Fintype.sum_prod_type' (fun x b => ‖
    (U * permutationQueryMatrix (hammingSecondBitRule n) binaryMinusResponse) (x,b) x‖ ^ 2)]
  have hTerm (x : Word n) (b : Fin 2) :
      ‖(U * permutationQueryMatrix (hammingSecondBitRule n) binaryMinusResponse) (x,b) x‖ ^ 2 =
        ‖binaryMinusResponse b‖ ^ 2 := by
    have h := hamming_even_source_readout_entry hn x x b
    rw [show (U * permutationQueryMatrix (hammingSecondBitRule n) binaryMinusResponse)
      (x,b) x = _ from h, norm_mul, mul_pow, Complex.sq_norm (algNormAmp x x),
      (theorem_3_2 hn x).2.1, one_mul]
  have hψ : (∑ b : Fin 2, ‖binaryMinusResponse b‖ ^ 2) = 1 := binary_minus_response_normalized
  simp only [hTerm, hψ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hc : (Fintype.card (Word n) : ℝ) = (2 : ℝ) ^ n := by
    have h := natCard_word n
    rw [Nat.card_eq_fintype_card] at h
    exact_mod_cast h
  rw [hc]
  field_simp [show (2 : ℝ) ^ n ≠ 0 by positivity]

/-- The even-word optimum is one for every response dimension at least two, as asserted
in [MeyerPommersheim2009], §5. -/
theorem hamming_even_permutation_readout_optimum {n r : ℕ} (hn : Even n) (hr : 2 ≤ r) :
    permutationReadoutOptimum n r = 1 := by
  have : NeZero r := ⟨by omega⟩
  obtain ⟨U, hU, h⟩ := hamming_even_binary_readout_attains_one hn
  obtain ⟨τ, φ, V, hφ, hV, hh⟩ :=
    permutation_readout_response_embedding hr (hammingSecondBitRule n) binaryMinusResponse
      binary_minus_response_normalized U hU
  have hv : (1 : ℝ) ∈ permutationReadoutValues n r := ⟨τ, φ, V, hφ, hV, hh.trans h⟩
  apply le_antisymm
  · apply csSup_le (permutation_readout_values_nonempty n r)
    rintro p ⟨σ, ψ, W, hψ, hW, rfl⟩
    exact permutation_readout_success_le_one σ ψ hψ W hW
  · exact le_csSup (permutation_readout_values_bddAbove n r) hv

/-- The standard additive rule at one data bit swaps exactly at distance one. -/
def hammingOneBitRule (d : Fin 2) : Equiv.Perm (Fin 2) :=
  if d = 0 then Equiv.refl _ else Equiv.swap 0 1

/-- With a zero input response, the output response indicates whether to complement the query. -/
private def hammingOneBitDecode (p : Word 1 × Fin 2) : Word 1 × Fin 2 :=
  (if p.2 = 0 then p.1 else compl p.1, p.2)

/-- The controlled complement is its own inverse. -/
private theorem hamming_one_bit_decode_involutive : Function.Involutive hammingOneBitDecode := by
  rintro ⟨a, b⟩
  by_cases hb : b = 0 <;> simp [hammingOneBitDecode, hb, compl_compl]

/-- The standard additive one-bit strategy attains success one in Eq. (5.3). -/
theorem hamming_one_bit_binary_readout_attains_one :
    ∃ (U : Matrix (Word 1 × Fin 2) (Word 1 × Fin 2) ℂ), U ∈ Matrix.unitaryGroup _ _ ∧
      permutationReadoutSuccess hammingOneBitRule (Ket 0) U = 1 := by
  let U := permMatrix hammingOneBitDecode
  let B := permutationQueryMatrix hammingOneBitRule (Ket 0)
  refine ⟨U, permMatrix_unitary hamming_one_bit_decode_involutive, ?_⟩
  have hU (p : Word 1 × Fin 2) : (U * B) p p.1 = B (hammingOneBitDecode p) p.1 := by
    rw [Matrix.mul_apply]
    have he (q : Word 1 × Fin 2) : p = hammingOneBitDecode q ↔ hammingOneBitDecode p = q :=
      ⟨fun h => by rw [h, hamming_one_bit_decode_involutive], fun h => by
        rw [← h, hamming_one_bit_decode_involutive]⟩
    simp only [U, permMatrix, Matrix.of_apply, he, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hB (a : Word 1) (b : Fin 2) : B (hammingOneBitDecode (a,b)) a = walshScale 1 := by
    fin_cases b
    · change B (a, 0) a = _
      rw [show B (a, 0) a = _ from permutation_query_matrix_entry hammingOneBitRule (Ket 0) a a 0]
      simp [hammingOneBitRule, Ket, dist_self]
    · change B (compl a, 1) a = _
      rw [show B (compl a, 1) a = _ from
        permutation_query_matrix_entry hammingOneBitRule (Ket 0) a (compl a) 1]
      simp [hammingOneBitRule, Ket, dist_compl_self]
  change (1 / (2 : ℝ) ^ 1) * (∑ p : Word 1 × Fin 2, ‖(U * B) p p.1‖ ^ 2) = 1
  have ht (p : Word 1 × Fin 2) : (U * B) p p.1 = walshScale 1 := by
    rw [hU]
    exact hB p.1 p.2
  have hc : Fintype.card (Word 1) = 2 := by
    have h := natCard_word 1
    rw [Nat.card_eq_fintype_card] at h
    exact h
  simp [ht, walsh_scale_norm_sq, Fintype.card_prod, hc]
  norm_num

/-- At `n = 1` the binary optimum is one, giving the missing boundary case in
[MeyerPommersheim2009], §5, p. 10. -/
theorem hamming_one_bit_binary_readout_optimum : permutationReadoutOptimum 1 2 = 1 := by
  obtain ⟨U, hU, h⟩ := hamming_one_bit_binary_readout_attains_one
  have hv : (1 : ℝ) ∈ permutationReadoutValues 1 2 :=
    ⟨hammingOneBitRule, Ket 0, U, normalized_ket _, hU, h⟩
  apply le_antisymm
  · apply csSup_le (permutation_readout_values_nonempty 1 2)
    rintro p ⟨σ, ψ, V, hψ, hV, rfl⟩
    exact permutation_readout_success_le_one σ ψ hψ V hV
  · exact le_csSup (permutation_readout_values_bddAbove 1 2) hv

/-- The set of normalized responses is compact in the product topology. -/
private theorem normalized_permutation_response_isCompact (r : ℕ) :
    IsCompact {ψ : Fin r → ℂ | Normalized ψ} := by
  let D : Set (Fin r → ℂ) := Set.pi Set.univ (fun _ => Metric.closedBall 0 1)
  have hD : IsCompact D := isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
  apply hD.of_isClosed_subset
  · apply isClosed_eq
    · change Continuous (fun ψ : Fin r → ℂ => ∑ b, ‖ψ b‖ ^ 2)
      fun_prop
    · exact continuous_const
  · intro ψ hψ b _
    change ∑ i, ‖ψ i‖ ^ 2 = 1 at hψ
    have hb : ‖ψ b‖ ^ 2 ≤ 1 :=
      (Finset.single_le_sum (fun i _ => sq_nonneg (‖ψ i‖)) (Finset.mem_univ b)).trans_eq hψ
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg (ψ b)]

/-- The probability is continuous in the response and final unitary for a given permutation rule. -/
private theorem permutation_readout_continuous {n r : ℕ}
    (σ : Fin (n + 1) → Equiv.Perm (Fin r)) :
    Continuous (fun p : (Fin r → ℂ) × Matrix (Word n × Fin r) (Word n × Fin r) ℂ =>
      permutationReadoutSuccess σ p.1 p.2) := by
  simp only [permutationReadoutSuccess, Matrix.mul_apply, permutationQueryMatrix, Matrix.of_apply]
  fun_prop

/-- Every positive response dimension has an optimizer in the source strategy set. -/
theorem permutation_readout_optimum_attained (n r : ℕ) [NeZero r] :
    permutationReadoutOptimum n r ∈ permutationReadoutValues n r := by
  let D : Set ((Fin r → ℂ) × Matrix (Word n × Fin r) (Word n × Fin r) ℂ) :=
    {ψ | Normalized ψ} ×ˢ Matrix.unitaryGroup (Word n × Fin r) ℂ
  have hD : IsCompact D := (normalized_permutation_response_isCompact r).prod
    (Qatlib.Papers.Trainability23.HaarAverages.isCompact_unitaryGroup _)
  have hset : permutationReadoutValues n r =
      ⋃ σ : Fin (n + 1) → Equiv.Perm (Fin r),
        (fun p => permutationReadoutSuccess σ p.1 p.2) '' D := by
    ext z
    simp only [permutationReadoutValues, D, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image,
      Prod.exists, Set.mem_prod]
    simp_rw [and_assoc]
    rfl
  have hc : IsCompact (permutationReadoutValues n r) := by
    rw [hset]
    exact isCompact_iUnion (fun σ => hD.image (permutation_readout_continuous σ))
  obtain ⟨p, hp, hmax⟩ := hc.exists_isMaxOn (permutation_readout_values_nonempty n r)
    continuous_id.continuousOn
  have he : permutationReadoutOptimum n r = p := le_antisymm
    (csSup_le (permutation_readout_values_nonempty n r) fun q hq => hmax hq)
    (le_csSup (permutation_readout_values_bddAbove n r) hp)
  rwa [he]

/-- A perfect source readout requires orthogonal query columns. -/
private theorem permutation_query_gram_of_perfect {n r : ℕ}
    (σ : Fin (n + 1) → Equiv.Perm (Fin r)) (ψ : Fin r → ℂ) (hψ : Normalized ψ)
    (U : Matrix (Word n × Fin r) (Word n × Fin r) ℂ) (hU : U ∈ Matrix.unitaryGroup _ _)
    (hperfect : permutationReadoutSuccess σ ψ U = 1) :
    (permutationQueryMatrix σ ψ)ᴴ * permutationQueryMatrix σ ψ = 1 := by
  let B := permutationQueryMatrix σ ψ
  let C := U * B
  have hU' : Uᴴ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hU
    rwa [Matrix.star_eq_conjTranspose] at h
  have hG : Cᴴ * C = Bᴴ * B := by
    simp only [C, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U B, hU', Matrix.one_mul]
  let f (x a : Word n) := ∑ b : Fin r, ‖C (x, b) a‖ ^ 2
  have hf0 (x a : Word n) : 0 ≤ f x a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcol (a : Word n) : (∑ x, f x a) = 1 := by
    change (∑ x : Word n, ∑ b : Fin r, ‖C (x,b) a‖ ^ 2) = 1
    rw [← Fintype.sum_prod_type']
    change (∑ p : Word n × Fin r, ‖C p a‖ ^ 2) = 1
    calc
      _ = ‖(WithLp.toLp 2 (fun p => C p a) : EuclideanSpace ℂ (Word n × Fin r))‖ ^ 2 :=
        (EuclideanSpace.norm_sq_eq _).symm
      _ = ((Cᴴ * C) a a).re := col_norm_sq_eq_gram C a
      _ = 1 := by
        rw [hG, ← col_norm_sq_eq_gram B a, EuclideanSpace.norm_sq_eq]
        exact permutation_query_column_normalized σ ψ hψ a
  have hle (a : Word n) : f a a ≤ 1 := by
    rw [← hcol a]
    exact Finset.single_le_sum (fun x _ => hf0 x a) (Finset.mem_univ a)
  have hsum : (∑ a, f a a) = (2 : ℝ) ^ n := by
    change (1 / (2 : ℝ) ^ n) * (∑ p : Word n × Fin r, ‖C p p.1‖ ^ 2) = 1 at hperfect
    rw [Fintype.sum_prod_type' (fun x b => ‖C (x, b) x‖ ^ 2)] at hperfect
    change (1 / (2 : ℝ) ^ n) * (∑ a, f a a) = 1 at hperfect
    field_simp [show (2 : ℝ) ^ n ≠ 0 by positivity] at hperfect
    linarith
  have hdiff : (∑ a, (1 - f a a)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have h := natCard_word n
    rw [Nat.card_eq_fintype_card] at h
    exact sub_eq_zero.mpr (by exact_mod_cast h)
  have hdiag (a : Word n) : f a a = 1 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sub_nonneg.mpr (hle x))).mp hdiff a
      (Finset.mem_univ a)
    linarith
  have hCzero (x a : Word n) (hxa : x ≠ a) (b : Fin r) : C (x, b) a = 0 := by
    have hz : (∑ z ∈ Finset.univ.erase a, f z a) = 0 := by
      have h := Finset.sum_erase_add Finset.univ (f · a) (Finset.mem_univ a)
      rw [hcol, hdiag] at h
      linarith
    have hf := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hf0 z a)).mp hz x
      (Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ _⟩)
    have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => sq_nonneg (‖C (x,c) a‖))).mp hf b
      (Finset.mem_univ b)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hb)
  change Bᴴ * B = 1
  rw [← hG]
  ext a a'
  by_cases haa : a = a'
  · subst a'
    have hm : (Cᴴ * C) a a = (1 : ℂ) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
        ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum]
      rw [Fintype.sum_prod_type' (fun x b => ‖C (x,b) a‖ ^ 2)]
      change ((∑ x, f x a : ℝ) : ℂ) = 1
      rw [hcol, Complex.ofReal_one]
    rw [hm, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne haa, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    rintro ⟨x, b⟩ _
    by_cases hx : x = a
    · subst x
      simp [hCzero a a' haa b]
    · simp [Matrix.conjTranspose_apply, hCzero x a hx b]

/-- Every binary permutation is the identity or the transposition. -/
private theorem binary_permutation_cases (p : Equiv.Perm (Fin 2)) :
    p = Equiv.refl _ ∨ p = Equiv.swap 0 1 := by
  have hp : p 0 ≠ p 1 := p.injective.ne (by decide)
  by_cases h : p 0 = 0
  · left
    apply Equiv.ext
    intro b
    fin_cases b
    · exact h
    · change p 1 = 1
      apply Fin.ext
      have hne : (p 1).val ≠ 0 := fun hv => hp (h.trans (Fin.ext hv).symm)
      omega
  · have h0 : p 0 = 1 := by
      apply Fin.ext
      have hne : (p 0).val ≠ 0 := fun hv => h (Fin.ext hv)
      omega
    right
    apply Equiv.ext
    intro b
    fin_cases b
    · change p 0 = Equiv.swap 0 1 0
      rw [Equiv.swap_apply_left]
      exact h0
    · change p 1 = Equiv.swap 0 1 1
      rw [Equiv.swap_apply_right]
      apply Fin.ext
      have hne : (p 1).val ≠ 1 := fun hv => hp (h0.trans (Fin.ext hv).symm)
      omega

/-- The Boolean distance function induced by the binary identity/transposition rule. -/
private def binaryPermutationDistance {n : ℕ}
    (σ : Fin (n + 1) → Equiv.Perm (Fin 2)) (d : ℕ) : ZMod 2 :=
  if hd : d ≤ n then if σ ⟨d, Nat.lt_succ_of_le hd⟩ 0 = 0 then 0 else 1 else 0

/-- The real response overlap splits into its symmetric and antisymmetric parts. -/
private theorem binary_response_overlap (ψ : Fin 2 → ℂ) (p q : Equiv.Perm (Fin 2)) :
    (∑ b : Fin 2, (star (ψ (p.symm b)) * ψ (q.symm b)).re) =
      Complex.normSq (ψ 0 + ψ 1) / 2 + (Complex.normSq (ψ 0 - ψ 1) / 2) *
        ((if p 0 = 0 then (1 : ℝ) else -1) * (if q 0 = 0 then (1 : ℝ) else -1)) := by
  rcases binary_permutation_cases p with rfl | rfl <;>
    rcases binary_permutation_cases q with rfl | rfl <;>
    simp [Fin.sum_univ_two, Complex.normSq_apply, Complex.mul_re,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] <;> ring

/-- The response bits yield the two signs of the integer learning matrix. -/
private theorem binary_permutation_distance_sign {n : ℕ}
    (σ : Fin (n + 1) → Equiv.Perm (Fin 2)) (d : Fin (n + 1)) :
    ((-1 : ℤ) ^ (binaryPermutationDistance σ d.val).val : ℤ) =
      if σ d 0 = 0 then 1 else -1 := by
  have hd : d.val ≤ n := Nat.lt_succ_iff.mp d.isLt
  rcases binary_permutation_cases (σ d) with h | h
  · simp [binaryPermutationDistance, hd, h]
  · have hone : ZMod.val (1 : ZMod 2) = 1 := by decide
    simp [binaryPermutationDistance, hd, h, hone]

/-- The real overlap of two scaled reply coordinates factors out the squared Walsh scale. -/
private theorem scaled_response_overlap (n : ℕ) (u v : ℂ) :
    (star (walshScale n * u) * (walshScale n * v)).re =
      (1 / (2 : ℝ) ^ n) * (star u * v).re := by
  rw [star_mul]
  rw [show star u * star (walshScale n) * (walshScale n * v) =
      (star (walshScale n) * walshScale n) * (star u * v) by ring]
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    walsh_scale_norm_sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The real query Gram is the symmetric response mass times the all-ones matrix plus the
antisymmetric response mass times the sign Gram, with the normalization of Eq. (5.2). -/
private theorem binary_permutation_query_gram_re {n : ℕ}
    (σ : Fin (n + 1) → Equiv.Perm (Fin 2)) (ψ : Fin 2 → ℂ) (a a' : Word n) :
    let A := Complex.normSq (ψ 0 + ψ 1) / 2
    let B := Complex.normSq (ψ 0 - ψ 1) / 2
    let S := learningMatrix (fun y x : Word n => binaryPermutationDistance σ (dist y x))
    (((permutationQueryMatrix σ ψ)ᴴ * permutationQueryMatrix σ ψ) a a').re =
      (1 / (2 : ℝ) ^ n) * (A * (Fintype.card (Word n) : ℝ) + B * ((S.transpose * S) a a' : ℤ)) := by
  intro A B S
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Fintype.sum_prod_type' (fun x b =>
    (star (permutationQueryMatrix σ ψ (x, b) a) * permutationQueryMatrix σ ψ (x, b) a').re)]
  simp_rw [permutation_query_matrix_entry, scaled_response_overlap, ← Finset.mul_sum,
    binary_response_overlap ψ]
  have hs (x y : Word n) :
      (if σ ⟨dist y x, Nat.lt_succ_of_le (dist_le y x)⟩ 0 = 0 then (1 : ℝ) else -1) =
        (S x y : ℝ) := by
    have h := binary_permutation_distance_sign σ ⟨dist y x, Nat.lt_succ_of_le (dist_le y x)⟩
    dsimp [S, learningMatrix]
    by_cases hzero : σ ⟨dist y x, Nat.lt_succ_of_le (dist_le y x)⟩ 0 = 0
    · rw [ite_eq_left hzero] at h ⊢
      exact_mod_cast h.symm
    · rw [ite_eq_right hzero] at h ⊢
      exact_mod_cast h.symm
  simp_rw [hs]
  change (1 / (2 : ℝ) ^ n) * (∑ x : Word n, (A + B * ((S x a : ℝ) * (S x a' : ℝ)))) =
    (1 / (2 : ℝ) ^ n) * (A * (Fintype.card (Word n) : ℝ) + B * ((∑ x, S x a * S x a') : ℤ))
  push_cast
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The sum of the entries of an integer column Gram matrix is a sum of squares. -/
private theorem integer_column_gram_sum_nonneg {X C : Type*} [Fintype X] [Fintype C]
    (S : Matrix X C ℤ) : 0 ≤ ∑ a : C, ∑ a' : C, (S.transpose * S) a a' := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset C)) (t := (Finset.univ : Finset X))]
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  exact Finset.sum_nonneg fun x _ => mul_self_nonneg (∑ a, S x a)

/-- For odd data length greater than one, a binary permutation and terminal unitary cannot
read every hidden word with certainty. This connects Eq. (5.3) to Theorem 4.2. -/
theorem hamming_odd_binary_readout_not_perfect {n : ℕ}
    (hn : 1 < n) (hodd : n % 2 = 1)
    (σ : Fin (n + 1) → Equiv.Perm (Fin 2)) (ψ : Fin 2 → ℂ) (hψ : Normalized ψ)
    (U : Matrix (Word n × Fin 2) (Word n × Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup _ _) :
    permutationReadoutSuccess σ ψ U ≠ 1 := by
  intro hperfect
  have hGram := permutation_query_gram_of_perfect σ ψ hψ U hU hperfect
  let A := Complex.normSq (ψ 0 + ψ 1) / 2
  let B := Complex.normSq (ψ 0 - ψ 1) / 2
  let f (a x : Word n) := binaryPermutationDistance σ (dist a x)
  let S := learningMatrix f
  let G := S.transpose * S
  have hAn : 0 ≤ A := div_nonneg (Complex.normSq_nonneg _) (by norm_num)
  have hBn : 0 ≤ B := div_nonneg (Complex.normSq_nonneg _) (by norm_num)
  have hN : Fintype.card (Word n) = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card, natCard_word]
  have hN2 : 2 < Fintype.card (Word n) := by
    rw [hN]
    have h : (2 : ℕ) ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at h
    omega
  have hN_even : Even (Fintype.card (Word n)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [hN, pow_succ]
    exact ⟨2 ^ m, by omega⟩
  have hdifferent : (0 : Word n) ≠ oneWord := by
    intro he
    have h := congrFun he ⟨0, by omega⟩
    simp [oneWord] at h
  have hformula (a a' : Word n) :=
    binary_permutation_query_gram_re σ ψ a a'
  have hoff (a a' : Word n) (haa' : a ≠ a') :
      A * (Fintype.card (Word n) : ℝ) + B * (G a a' : ℝ) = 0 := by
    have h := hformula a a'
    change (((permutationQueryMatrix σ ψ)ᴴ * permutationQueryMatrix σ ψ) a a').re =
      (1 / (2 : ℝ) ^ n) * (A * (Fintype.card (Word n) : ℝ) + B * (G a a' : ℝ)) at h
    rw [hGram, Matrix.one_apply_ne haa', Complex.zero_re] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by positivity)
  have hB : 0 < B := by
    by_contra! hnB
    have hz : B = 0 := le_antisymm hnB hBn
    have h0 := hoff 0 oneWord hdifferent
    rw [hz, zero_mul, add_zero] at h0
    have h := hformula 0 0
    change (((permutationQueryMatrix σ ψ)ᴴ * permutationQueryMatrix σ ψ) 0 0).re =
      (1 / (2 : ℝ) ^ n) * (A * (Fintype.card (Word n) : ℝ) + B * (G 0 0 : ℝ)) at h
    rw [hGram, Matrix.one_apply_eq, Complex.one_re, h0, hz, zero_mul, add_zero, mul_zero] at h
    norm_num at h
  let k := G 0 oneWord
  have hconstant (a a' : Word n) (haa' : a ≠ a') : G a a' = k := by
    have h : B * (G a a' : ℝ) = B * (k : ℝ) :=
      (add_left_cancel ((hoff a a' haa').trans (hoff 0 oneWord hdifferent).symm))
    exact_mod_cast mul_left_cancel₀ (ne_of_gt hB) h
  have hk_nonpos : k ≤ 0 := by
    by_contra! hp
    have hp' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hp
    have h0 := hoff 0 oneWord hdifferent
    have hnA : 0 ≤ A * (Fintype.card (Word n) : ℝ) := mul_nonneg hAn (by positivity)
    linarith [mul_pos hB hp']
  have hentry (a a' : Word n) : G a a' =
      (Fintype.card (Word n) : ℤ) - 2 * (hammingDist f a a' : ℤ) := by
    change (S.transpose * S) a a' = _
    simp only [Matrix.mul_apply, Matrix.transpose_apply, S, learningMatrix]
    exact learningMatrix_col_inner f a a'
  have hdiag (a : Word n) : G a a = Fintype.card (Word n) := by
    rw [hentry]
    simp [hammingDist]
  have hk_zero : k = 0 := by
    by_contra hne
    have hk_even : k ≤ -2 := by
      have h := hentry 0 oneWord
      change k = _ at h
      obtain ⟨m, hm⟩ := hN_even
      omega
    have hrow (a : Word n) : (∑ a' : Word n, G a a') ≤ -1 := by
      have he : (∑ a' ∈ Finset.univ.erase a, G a a') =
          ((Fintype.card (Word n) : ℤ) - 1) * k := by
        rw [Finset.sum_congr rfl (fun a' ha' => hconstant a a'
          (Ne.symm (Finset.mem_erase.mp ha').1))]
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
          nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card (Word n)), Nat.cast_one]
      have h := Finset.sum_erase_add Finset.univ (G a) (Finset.mem_univ a)
      rw [he, hdiag] at h
      have hmul := mul_le_mul_of_nonneg_left hk_even
        (by omega : 0 ≤ (Fintype.card (Word n) : ℤ) - 1)
      linarith
    have htotal : (∑ a : Word n, ∑ a' : Word n, G a a') ≤
        ∑ _a : Word n, (-1 : ℤ) := Finset.sum_le_sum (fun a _ => hrow a)
    have hnonneg := integer_column_gram_sum_nonneg S
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg, mul_one] at htotal
    change 0 ≤ ∑ a : Word n, ∑ a' : Word n, G a a' at hnonneg
    omega
  apply theorem_4_2 hn hodd (binaryPermutationDistance σ)
  refine ⟨?_, ?_⟩
  · intro x a
    change (-1 : ℤ) ^ (f a x).val = 1 ∨ (-1 : ℤ) ^ (f a x).val = -1
    rcases zmod2_eq_zero_or_one (f a x) with h | h
    · exact Or.inl (by rw [h]; decide)
    · exact Or.inr (by rw [h]; decide)
  · change G = (Fintype.card (Word n) : ℤ) • 1
    ext a a'
    by_cases haa' : a = a'
    · subst a'
      simp [hdiag]
    · simp [hconstant a a' haa', hk_zero, haa']

/-- The binary response dimension has optimal success strictly below one at odd data length
greater than one. The endpoint `n = 1` instead has an explicit perfect strategy. -/
theorem hamming_odd_binary_readout_optimum_lt_one {n : ℕ}
    (hn : 1 < n) (hodd : n % 2 = 1) : permutationReadoutOptimum n 2 < 1 := by
  obtain ⟨σ, ψ, U, hψ, hU, h⟩ := permutation_readout_optimum_attained n 2
  rw [← h]
  exact lt_of_le_of_ne (permutation_readout_success_le_one σ ψ hψ U hU)
    (hamming_odd_binary_readout_not_perfect hn hodd σ ψ hψ U hU)

end Qatlib.Papers.HammingDist09.MainResults
