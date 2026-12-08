/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Rank loss for a uniform binary matrix

The linear-algebra estimate in [SantoliSchaffner2017], footnote f
([arXiv v3](https://arxiv.org/pdf/1603.07856v3#page=9)), considers a matrix
whose rows are independent uniform binary vectors. A fixed nonzero functional
annihilates exactly half the possible rows. Counting the row tables that lie
in any such hyperplane gives a bound on the fraction with a nontrivial kernel.
-/

open Matrix

namespace Qatlib.Papers.SimonSymKey16.RandomAnalysis

private abbrev BinaryRow (n : ℕ) := Fin n → ZMod 2

private def pairWith {n : ℕ} (v : BinaryRow n) : BinaryRow n →ₗ[ZMod 2] ZMod 2 where
  toFun r := v ⬝ᵥ r
  map_add' r s := dotProduct_add v r s
  map_smul' a r := dotProduct_smul a v r

private noncomputable def orthogonalRows {n : ℕ} (v : BinaryRow n) : Finset (BinaryRow n) := by
  classical
  exact Finset.univ.filter (fun row => pairWith v row = 0)

/-- A nonzero functional on the space of binary rows has a codimension-one kernel. -/
private theorem orthogonal_rows_card {n : ℕ} {v : BinaryRow n} (hv : v ≠ 0) :
    (orthogonalRows v).card = 2 ^ (n - 1) := by
  classical
  let f := pairWith v
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have onto : Function.Surjective f := by
    intro a
    refine ⟨Pi.single i (a / v i), ?_⟩
    change v ⬝ᵥ Pi.single i (a / v i) = a
    rw [dotProduct_single, mul_comm, div_mul_cancel₀ _ hi]
  have hdim := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_self, Module.finrank_pi,
    Fintype.card_fin] at hdim
  let _ : Fintype f.ker := Fintype.ofFinite _
  let equiv : (orthogonalRows v) ≃ f.ker :=
    { toFun := fun row => ⟨row.1, (Finset.mem_filter.mp row.2).2⟩
      invFun := fun row => ⟨row.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, row.2⟩⟩
      left_inv := fun row => Subtype.ext (by rfl)
      right_inv := fun row => Subtype.ext (by rfl) }
  rw [← Fintype.card_coe, Fintype.card_congr equiv, Module.card_eq_pow_finrank (K := ZMod 2),
    ZMod.card, show Module.finrank (ZMod 2) f.ker = n - 1 by omega]

/-- Binary row tables with a nonzero vector in their right kernel. -/
noncomputable def rankDeficient (n m : ℕ) : Finset (Fin m → Fin n → ZMod 2) := by
  classical
  exact Finset.univ.filter (fun rows =>
    ∃ v : Fin n → ZMod 2, v ≠ 0 ∧ ∀ i, v ⬝ᵥ rows i = 0)

/-- The counted event consists of exactly the matrices annihilating a nonzero vector. -/
theorem mem_rank_deficient {n m : ℕ} (rows : Fin m → Fin n → ZMod 2) :
    rows ∈ rankDeficient n m ↔ ∃ v : Fin n → ZMod 2, v ≠ 0 ∧ ∀ i, v ⬝ᵥ rows i = 0 := by
  classical
  simp [rankDeficient]

/-- Each nonzero functional accounts for at most one product of independently
chosen hyperplane rows, giving the union bound on the number of rank-deficient tables. -/
theorem rank_deficient_count_le (n m : ℕ) :
    (rankDeficient n m).card ≤ (2 ^ n - 1) * (2 ^ (n - 1)) ^ m := by
  classical
  have hunion : rankDeficient n m = (Finset.univ.erase (0 : BinaryRow n)).biUnion
      (fun v => Fintype.piFinset (fun _ : Fin m => orthogonalRows v)) := by
    ext rows
    have hm (v : BinaryRow n) (i : Fin m) :
        rows i ∈ orthogonalRows v ↔ v ⬝ᵥ rows i = 0 := by
      constructor
      · intro h
        exact (Finset.mem_filter.mp h).2
      · intro h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    simp [mem_rank_deficient, hm]
  have hcard : (Finset.univ.erase (0 : BinaryRow n)).card = 2 ^ n - 1 := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ _), ZMod.card]
  rw [hunion, ← hcard]
  apply Finset.card_biUnion_le_card_mul
  intro v hv
  rw [Fintype.card_piFinset_const, orthogonal_rows_card (Finset.mem_erase.mp hv).1]

/-- Under the uniform law on binary row tables, the probability of rank loss
is at most the number of nonzero column vectors divided by two to the row count. -/
theorem rank_deficient_fraction_le (n m : ℕ) (hn : 0 < n) :
    ((rankDeficient n m).card : ℝ) / Fintype.card (Fin m → Fin n → ZMod 2) ≤
      ((2 ^ n - 1 : ℕ) : ℝ) / 2 ^ m := by
  have hcount : ((rankDeficient n m).card : ℝ) ≤
      ((2 ^ n - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (n - 1)) ^ m := by
    exact_mod_cast rank_deficient_count_le n m
  have hcard : Fintype.card (Fin m → Fin n → ZMod 2) = (2 ^ n) ^ m := by
    simp [ZMod.card]
  have hpow : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
    calc
      (2 : ℝ) ^ n = 2 ^ (1 + (n - 1)) := by
        congr 1
        omega
      _ = _ := by rw [pow_add, pow_one]
  simp only [hcard, Nat.cast_pow, Nat.cast_ofNat]
  rw [hpow, mul_pow]
  apply (div_le_div_of_nonneg_right hcount (by positivity)).trans
  apply le_of_eq
  field_simp

/-- With twice as many rows as columns, the uniform rank-loss fraction is at most
one over two to the number of columns. -/
theorem rank_deficient_fraction_twice {n : ℕ} (hn : 0 < n) :
    ((rankDeficient n (2 * n)).card : ℝ) / Fintype.card (Fin (2 * n) → Fin n → ZMod 2) ≤
      1 / 2 ^ n := by
  refine (rank_deficient_fraction_le n (2 * n) hn).trans ?_
  have h : ((2 ^ n - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.sub_le (2 ^ n) 1
  rw [two_mul, pow_add, ← div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (div_le_one (by positivity)).2 h

end Qatlib.Papers.SimonSymKey16.RandomAnalysis
