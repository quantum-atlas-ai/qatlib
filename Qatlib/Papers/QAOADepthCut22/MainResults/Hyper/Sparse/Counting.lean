/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Coverage
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Expected number of labels with small collision witnesses

For s labels the s·k site choices and s clause choices are balanced by
the s(k+1) independent coordinates. Thus the bound on the expectation
has no dependence on the size of the universe.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open scoped BigOperators Classical

variable {V E : Type} [Fintype V] [Nonempty V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {k R d : ℕ}

/-- Total multiplicity of witnesses of cardinality s, charging one unit
to each of the s labels. -/
def charge (T : E → Fin (k+1) → V) (s : ℕ) :=
  ∑ S ∈ Finset.univ.powersetCard s,
    (s:ℝ) * flag ((S.biUnion (support T)).card ≤ s*k)

omit [Fintype V] [Nonempty V] in
/-- Every exceptional label is charged at least once. -/
theorem count (T : E → Fin (k+1) → V) (R : ℕ) :
    ((clusters T R).card : ℝ) ≤ ∑ s ∈ Finset.range (R+1), charge T s := by
  let group (s : ℕ) (S : Finset E) :=
    if (S.biUnion (support T)).card ≤ s*k then S else ∅
  let U (s : ℕ) := (Finset.univ.powersetCard s).biUnion (group s)
  have hs : clusters T R ⊆ (Finset.range (R+1)).biUnion U := by
    intro e he
    obtain ⟨S,he,hs,h⟩ := (Finset.mem_filter.mp he).2
    refine Finset.mem_biUnion.mpr ⟨S.card,Finset.mem_range.mpr (by omega),
      Finset.mem_biUnion.mpr ⟨S,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩,?_⟩⟩
    rwa [show group S.card S = S from ite_eq_left h]
  have h := (Finset.card_le_card hs).trans Finset.card_biUnion_le
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  have h' : (U s).card ≤ ∑ S ∈ Finset.univ.powersetCard s, (group s S).card :=
    Finset.card_biUnion_le
  refine (Nat.cast_le.mpr h').trans ?_
  rw [Nat.cast_sum]
  refine Finset.sum_le_sum fun S hS => ?_
  have heq := (Finset.mem_powersetCard.mp hS).2
  by_cases hh : (S.biUnion (support T)).card ≤ s*k
  · rw [flag_one hh,show group s S = S from ite_eq_left hh,heq,mul_one]
  · rw [flag_zero hh,show group s S = ∅ from ite_eq_right hh,Finset.card_empty,
      Nat.cast_zero,mul_zero]

/-- Constant for size-s families when the number of clauses is at
most d times the number of variables. -/
def price (k d s : ℕ) : ℝ := d^s * ((s:ℝ) * ((s*k:ℕ) : ℝ)^((k+1)*s))

private theorem cancel (s k : ℕ) {n m d : ℝ} (hn : 0 < n) (hm : 0 ≤ m) (hd : m ≤ d*n) :
    m^s * ((s:ℝ) * (n^(s*k) * (((s*k:ℕ):ℝ) / n)^((k+1)*s))) ≤
      d^s * ((s:ℝ) * ((s*k:ℕ) : ℝ)^((k+1)*s)) := by
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm hd s) (by positivity)).trans_eq ?_
  rw [mul_pow,div_pow,show (k+1)*s = s*k+s by ring,pow_add n]
  field_simp

/-- Uniform expected charge for a given family size. -/
theorem charge_mean (s k : ℕ) (hn : s*k ≤ Fintype.card V)
    (he : Fintype.card E ≤ d * Fintype.card V) :
    (𝔼 T : E → Fin (k+1) → V, charge T s) ≤ price k d s := by
  let n : ℝ := Fintype.card V
  let P := n^(s*k) * (((s*k:ℕ):ℝ) / n)^((k+1)*s)
  unfold charge
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_card_nsmul _ _ (s*P) ?_).trans ?_
  · intro S hS
    rw [← Finset.mul_expect]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have h := few_sites S k hn
    rw [(Finset.mem_powersetCard.mp hS).2] at h
    exact h
  · rw [nsmul_eq_mul,Finset.card_powersetCard,Finset.card_univ]
    have hp : 0 ≤ P := by unfold P n;positivity
    have hm : ((Fintype.card E).choose s : ℝ) ≤ (Fintype.card E:ℝ)^s := by
      exact_mod_cast Nat.choose_le_pow _ _
    refine (mul_le_mul_of_nonneg_right hm (by positivity)).trans ?_
    exact cancel s k (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_nonneg _)
      (by unfold n; exact_mod_cast he)

/-- Expected cluster size at a fixed radius. -/
theorem expected_clusters (R k : ℕ) (hn : R*k ≤ Fintype.card V)
    (he : Fintype.card E ≤ d * Fintype.card V) :
    (𝔼 T : E → Fin (k+1) → V, ((clusters T R).card : ℝ)) ≤
      ∑ s ∈ Finset.range (R+1), price k d s := by
  refine (Finset.expect_le_expect (s := Finset.univ) fun T _ => count T R).trans ?_
  rw [Finset.expect_sum_comm]
  exact Finset.sum_le_sum fun s hs => charge_mean s k
    ((Nat.mul_le_mul_right k (Nat.le_of_lt_succ (Finset.mem_range.mp hs))).trans hn) he

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
