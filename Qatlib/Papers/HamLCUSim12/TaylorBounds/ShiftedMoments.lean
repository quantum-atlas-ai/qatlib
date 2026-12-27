/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HamLCUSim12.TaylorBounds.MomentBridge

@[expose] public section

/-!
# Shifted moments of multiproduct formulas

For positive, distinct nodes, the weights in [ChildsWiebe2012], Eq. (17), cancel inverse
powers 2 through 2k in steps of two. Every higher even inverse moment is nonzero.
Thus for k ≥ 1 the weights solve Eq. (19) exactly when χ = 1.

For χ ≥ 1, multiply each weight by the corresponding node to the power 2(χ−1) and
renormalize. A divided-difference recurrence shows the normalizing sum is positive
and each absolute coefficient can only decrease. The resulting weights solve all
the shifted rows. Bounds on simulation error and retry cost require separate arguments.

## References

* [Childs and Wiebe, 2012][ChildsWiebe2012], arXiv:1202.5822v1, Eqs. (16)–(19).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.HamLCUSim12.TaylorBounds

open Qatlib.Papers.HamLCUSim12.Multiproduct
open scoped BigOperators

section Powers

variable {ι : Type*} [DecidableEq ι] (x : ι → ℝ)

/-- A divided difference of a monomial. The exponent includes the order of
the divided difference, so the zeroth sum is one on every nonempty set. -/
private def powerSum (s : Finset ι) (n : ℕ) : ℝ :=
  ∑ q ∈ s, x q ^ (s.card - 1 + n) / ∏ j ∈ s.erase q, (x q - x j)

private theorem powerSum_zero (hinj : Function.Injective x) (s : Finset ι) (hs : s.Nonempty) :
    powerSum x s 0 = 1 := by
  have hd : ((Polynomial.X : Polynomial ℝ) ^ (s.card - 1)).degree < s.card := by
    rw [Polynomial.degree_X_pow]
    exact_mod_cast Nat.sub_lt (Finset.card_pos.mpr hs) (by decide : 0 < 1)
  have h := Lagrange.coeff_eq_sum hinj.injOn hd
  simpa only [powerSum, Nat.add_zero, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.coeff_X_pow_self] using h.symm

private theorem powerSum_succ (hinj : Function.Injective x) (s : Finset ι) {i : ι}
    (hi : i ∈ s) (n : ℕ) :
    powerSum x s (n + 1) = x i * powerSum x s n + powerSum x (s.erase i) (n + 1) := by
  apply sub_eq_iff_eq_add'.mp
  unfold powerSum
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_erase_add _ _ hi]
  have hstep : s.card - 1 + (n + 1) = s.card - 1 + n + 1 := by omega
  rw [hstep, pow_succ' (x i), mul_div_assoc, sub_self, add_zero]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨hqi, hqs⟩ := Finset.mem_erase.mp hq
  have hdiff : x q - x i ≠ 0 := sub_ne_zero.mpr (hinj.ne hqi)
  have hm : i ∈ s.erase q := Finset.mem_erase.mpr ⟨hqi.symm, hi⟩
  have hc : 0 < (s.erase q).card := Finset.card_pos.mpr ⟨i, hm⟩
  rw [Finset.card_erase_of_mem hqs] at hc
  have he : (s.erase i).card - 1 + (n + 1) = s.card - 1 + n := by
    rw [Finset.card_erase_of_mem hi]
    omega
  rw [he, pow_succ', ← mul_div_assoc, ← sub_div, ← sub_mul,
    ← Finset.mul_prod_erase _ _ hm, Finset.erase_right_comm, mul_div_mul_left _ _ hdiff]

/-- Removing one index gives a recurrence with a nonnegative remainder. In
particular, a signed sum dominates each power, including the largest one. -/
private theorem le_powerSum (hx : ∀ i, 0 < x i) (hinj : Function.Injective x)
    (s : Finset ι) (i : ι) (hi : i ∈ s) (n : ℕ) :
    x i ^ n ≤ powerSum x s n := by
  induction s using Finset.strongInductionOn generalizing i n with
  | _ s ih =>
    induction n with
    | zero => rw [pow_zero, powerSum_zero x hinj s ⟨i, hi⟩]
    | succ n h =>
      rw [pow_succ', powerSum_succ x hinj s hi]
      refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left h (hx i).le) ?_
      rcases (s.erase i).eq_empty_or_nonempty with hzero | ⟨j, hj⟩
      · simp [hzero, powerSum]
      · exact (pow_nonneg (hx j).le _).trans (ih _ (Finset.erase_ssubset hi) j hj _)

end Powers

private theorem coeff_ratio (k : ℕ) (N : ℝ) (q : Fin (k + 1)) :
    mCoeff k N q = (mNode k N q ^ 2) ^ k /
      ∏ j ∈ Finset.univ.erase q, (mNode k N q ^ 2 - mNode k N j ^ 2) := by
  unfold mCoeff
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ q), ite_eq_left rfl, mul_one]
  calc
    _ = ∏ j ∈ Finset.univ.erase q,
        mNode k N q ^ 2 / (mNode k N q ^ 2 - mNode k N j ^ 2) := by
      exact Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.mem_erase.mp hj).1
    _ = _ := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ q)]
      simp

/-- The normalization factor of the shifted formula dominates each individual
node power. This also proves strict positivity without a sign assumption on the weights. -/
theorem node_power_le_normalizer (k : ℕ) (N : ℝ) (hN : 0 < N) (hd : NodesDistinct k N)
    (q : Fin (k + 1)) (n : ℕ) :
    mNode k N q ^ (2 * n) ≤ ∑ i, mCoeff k N i * mNode k N i ^ (2 * n) := by
  let x := fun i => mNode k N i ^ 2
  have hx : ∀ i, 0 < x i := fun i => pow_pos (multiproduct_node_pos k N hN i) _
  have he := le_powerSum x hx (multiproduct_squared_nodes_injective k N hN hd)
    Finset.univ q (Finset.mem_univ q) n
  rw [pow_mul]
  refine he.trans_eq ?_
  unfold powerSum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, pow_add, coeff_ratio, pow_mul]
  simp only [x, div_mul_eq_mul_div]

private theorem reciprocal_injective (k : ℕ) (N : ℝ) (hN : 0 < N) (hd : NodesDistinct k N) :
    Function.Injective (fun i => (mNode k N i ^ 2)⁻¹) := by
  intro i j h
  apply multiproduct_squared_nodes_injective k N hN hd
  simpa using congrArg Inv.inv h

private theorem reciprocal_ratio (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    a / (a - b) = -b⁻¹ / (a⁻¹ - b⁻¹) := by
  have he : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by field_simp
  rw [he, ← neg_sub a b, neg_div (a * b) (a - b), neg_div_neg_eq, div_div_eq_mul_div,
    ← mul_assoc, mul_comm b⁻¹ a, mul_assoc, inv_mul_cancel₀ hb, mul_one]

/-- Invert the squared nodes. All moments beyond order k factor into the signed
product of the reciprocal nodes and a positive divided difference. -/
private theorem reciprocal_moment (k n : ℕ) (N : ℝ) (hN : 0 < N) :
    (∑ q, mCoeff k N q / mNode k N q ^ (2 * (k + 1 + n))) =
      -(∏ q, -((mNode k N q ^ 2)⁻¹)) *
        powerSum (fun i => (mNode k N i ^ 2)⁻¹) Finset.univ n := by
  let y := fun q => (mNode k N q ^ 2)⁻¹
  have hn (q) := pow_ne_zero 2 (multiproduct_node_pos k N hN q).ne'
  have hc (q : Fin (k + 1)) : mCoeff k N q =
      (∏ j ∈ Finset.univ.erase q, -y j) / ∏ j ∈ Finset.univ.erase q, (y q - y j) := by
    unfold mCoeff
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ q), ite_eq_left rfl, mul_one,
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [ite_eq_right (Finset.mem_erase.mp hj).1]
    exact reciprocal_ratio _ _ (hn q) (hn j)
  unfold powerSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hc, Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, pow_mul,
    div_eq_mul_inv, ← inv_pow, show k + 1 + n = k + n + 1 by omega, pow_succ,
    ← Finset.prod_erase_mul _ (fun i => -y i) (Finset.mem_univ q)]
  dsimp only [y]
  ring

/-- For positive, distinct nodes, the first uncancelled moment has the sign of
`(-1)^k`. Its magnitude is the product of the reciprocal squared nodes. -/
theorem multiproduct_next_moment (k : ℕ) (N : ℝ) (hN : 0 < N) (hd : NodesDistinct k N) :
    (∑ q, mCoeff k N q / mNode k N q ^ (2 * (k + 1))) =
      -(∏ q, -((mNode k N q ^ 2)⁻¹)) := by
  have he := reciprocal_moment k 0 N hN
  rw [powerSum_zero _ (reciprocal_injective k N hN hd) _ Finset.univ_nonempty, mul_one] at he
  exact he

/-- Every inverse moment of order `2(k+1+n)` is nonzero for the original weights. -/
theorem multiproduct_higher_moment_ne_zero (k n : ℕ) (N : ℝ) (hN : 0 < N)
    (hd : NodesDistinct k N) :
    (∑ q, mCoeff k N q / mNode k N q ^ (2 * (k + 1 + n))) ≠ 0 := by
  have hx (q) : 0 < (mNode k N q ^ 2)⁻¹ :=
    inv_pos.mpr (pow_pos (multiproduct_node_pos k N hN q) _)
  have hp := le_powerSum _ hx (reciprocal_injective k N hN hd) Finset.univ
    (Fin.last k) (Finset.mem_univ _) n
  rw [reciprocal_moment k n N hN]
  refine mul_ne_zero (neg_ne_zero.mpr ?_) ((pow_pos (hx _) n).trans_le hp).ne'
  exact Finset.prod_ne_zero_iff.mpr fun q _ => neg_ne_zero.mpr (hx q).ne'

/-- For any positive number of cancellation rows, the original coefficients
in Eq. (17) satisfy Eq. (19) exactly at `χ = 1`. At larger shifts the final
required inverse moment is always nonzero. -/
theorem momentCondition_iff_one (k χ : ℕ) (N : ℝ) (hk : 0 < k) (hN : 0 < N)
    (hd : NodesDistinct k N) : MomentCondition k χ N (mCoeff k N) ↔ χ = 1 := by
  constructor
  · intro h
    by_cases hz : χ = 0
    · have he := h.2 0 hk
      simp [hz, h.1] at he
    by_contra hne
    have he := h.2 (k - 1) (by omega)
    rw [show 2 * χ + 2 * (k - 1) = 2 * (k + 1 + (χ - 2)) by omega] at he
    exact multiproduct_higher_moment_ne_zero k (χ - 2) N hN hd he
  · rintro rfl
    exact lemma4_moment_condition_chi_one k N hN hd

/-- Rescale by the shift in the exponents of Eq. (19). The normalizing sum must
be nonzero for the weights to have total mass one. -/
def shiftedCoeff (k χ : ℕ) (N : ℝ) (q : Fin (k + 1)) : ℝ :=
  mCoeff k N q * mNode k N q ^ (2 * (χ - 1)) /
    ∑ i, mCoeff k N i * mNode k N i ^ (2 * (χ - 1))

/-- The normalization factor is strictly positive for any shift. -/
theorem shifted_normalizer_pos (k χ : ℕ) (N : ℝ) (hN : 0 < N) (hd : NodesDistinct k N) :
    0 < ∑ i, mCoeff k N i * mNode k N i ^ (2 * (χ - 1)) :=
  (pow_pos (multiproduct_node_pos k N hN (Fin.last k)) _).trans_le
    (node_power_le_normalizer k N hN hd (Fin.last k) (χ - 1))

/-- The rescaling preserves every pointwise absolute coefficient cap. -/
theorem abs_shiftedCoeff_le (k χ : ℕ) (N : ℝ) (hN : 0 < N) (hd : NodesDistinct k N)
    (q : Fin (k + 1)) : |shiftedCoeff k χ N q| ≤ |mCoeff k N q| := by
  have hs := shifted_normalizer_pos k χ N hN hd
  have hp := pow_pos (multiproduct_node_pos k N hN q) (2 * (χ - 1))
  rw [shiftedCoeff, abs_div, abs_mul, abs_of_pos hs, abs_of_pos hp, div_le_iff₀ hs]
  exact mul_le_mul_of_nonneg_left (node_power_le_normalizer k N hN hd q _) (abs_nonneg _)

/-- The total absolute coefficient mass used in the linear-combination circuit
does not increase under the rescaling. -/
theorem shiftedCoeff_mass_le (k χ : ℕ) (N : ℝ) (hN : 0 < N) (hd : NodesDistinct k N) :
    ∑ q, |shiftedCoeff k χ N q| ≤ ∑ q, |mCoeff k N q| :=
  Finset.sum_le_sum fun q _ => abs_shiftedCoeff_le k χ N hN hd q

/-- Rescaling the coefficients reduces each shifted row to an ordinary moment.
For positive order, the rescaled weights solve every row of Eq. (19). -/
theorem momentCondition_shiftedCoeff (k χ : ℕ) (N : ℝ) (hN : 0 < N)
    (hd : NodesDistinct k N) (hχ : 1 ≤ χ) :
    MomentCondition k χ N (shiftedCoeff k χ N) := by
  have hden := (shifted_normalizer_pos k χ N hN hd).ne'
  constructor
  · unfold shiftedCoeff
    simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ hden]
  · intro j hj
    have he := (lemma4_moment_condition_chi_one k N hN hd).2 j hj
    let D := ∑ i, mCoeff k N i * mNode k N i ^ (2 * (χ - 1))
    calc
      _ = ∑ q, (mCoeff k N q / mNode k N q ^ (2 * 1 + 2 * j)) / D := by
        refine Finset.sum_congr rfl fun q _ => ?_
        have hn := (multiproduct_node_pos k N hN q).ne'
        rw [show 2 * χ + 2 * j = 2 * (χ - 1) + (2 * 1 + 2 * j) by omega, pow_add]
        change _ * _ / D / _ = _
        field_simp
      _ = 0 := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul] at he ⊢
        rw [he, zero_mul]

private theorem coeff_two_four :
    mCoeff 2 4 = (![1 / 45, -4 / 9, 64 / 45] : Fin 3 → ℝ) := by
  funext q
  unfold mCoeff
  rw [Fin.prod_univ_three]
  fin_cases q <;> norm_num [mNode]

/-- On nodes 1, 2, 4, the sixth inverse moment of the original weights is 1/64.
All three weights nevertheless satisfy the absolute bound of two in Lemma 8. -/
theorem multiproduct_sixth_moment_example :
    (∑ q, mCoeff 2 4 q / mNode 2 4 q ^ 6) = 1 / 64 ∧ ∀ q, |mCoeff 2 4 q| ≤ 2 := by
  constructor
  · rw [coeff_two_four, Fin.sum_univ_three]
    norm_num [mNode]
  · rw [coeff_two_four]
    intro q
    fin_cases q <;> norm_num

/-- On the same three nodes the rescaled weights solve Eq. (19) for χ = 2 and each
has absolute value at most two. -/
theorem shiftedCoeff_two_example :
    MomentCondition 2 2 4 (shiftedCoeff 2 2 4) ∧ ∀ q, |shiftedCoeff 2 2 4 q| ≤ 2 := by
  have hd : NodesDistinct 2 4 := by
    intro q
    fin_cases q <;> norm_num
  refine ⟨momentCondition_shiftedCoeff 2 2 4 (by norm_num) hd (by decide), fun q => ?_⟩
  exact (abs_shiftedCoeff_le 2 2 4 (by norm_num) hd q).trans (multiproduct_sixth_moment_example.2 q)

end Qatlib.Papers.HamLCUSim12.TaylorBounds
