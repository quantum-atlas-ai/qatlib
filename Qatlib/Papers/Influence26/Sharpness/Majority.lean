/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.InfluenceBound.Bridge.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Influence of odd majority

[Turturean2026], §9.3. Every coordinate is pivotal precisely on the middle slice
of the other coordinates. The squared estimate avoids any asymptotic approximations.
-/
@[expose] public section

namespace Qatlib.Papers.Influence26.Sharpness
open scoped BigOperators

/-- Number of positive signs; the signed cube represents +1 by the bit false. -/
def positiveCount {n : ℕ} (x : InfluenceBound.Cube (Fin n)) : ℕ :=
  ∑ i, if x i then 0 else 1

/-- Odd majority returns +1 exactly when more than half the coordinates are positive. -/
noncomputable def oddMajority (k : ℕ) (x : InfluenceBound.Cube (Fin (2*k+1))) : ℝ :=
  if k < positiveCount x then 1 else -1

/-- Opposite inputs have complementary counts. -/
private theorem positiveCount_complement {n : ℕ} (x : InfluenceBound.Cube (Fin n)) :
    positiveCount (fun i => !(x i)) + positiveCount x = n := by
  unfold positiveCount
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : Fin n, 1 := by
      apply Finset.sum_congr rfl
      intro i _
      cases hi : x i <;> simp [hi]
    _ = _ := by simp

/-- The uniform mean of odd majority is zero by complementation. -/
theorem oddMajority_mean (k : ℕ) : InfluenceBound.mean (oddMajority k) = 0 := by
  let comp : InfluenceBound.Cube (Fin (2*k+1)) → InfluenceBound.Cube (Fin (2*k+1)) :=
    fun x i => !(x i)
  have hinv : Function.Involutive comp := by intro x; funext i; simp [comp]
  have hpoint (x : InfluenceBound.Cube (Fin (2*k+1))) : oddMajority k (comp x) = -oddMajority k x := by
    have h := positiveCount_complement x
    dsimp only [comp]
    unfold oddMajority
    split_ifs <;> first | omega | norm_num
  have hsum : ∑ x, oddMajority k (comp x) = ∑ x, oddMajority k x :=
    Equiv.sum_comp (Function.Involutive.toPerm comp hinv) (oddMajority k)
  simp only [hpoint, Finset.sum_neg_distrib] at hsum
  have hz : (∑ x, oddMajority k x) = 0 := by linarith
  simp [InfluenceBound.mean, hz]

/-- Odd majority has uniform variance one for every dimension 2k+1. -/
theorem oddMajority_variance (k : ℕ) : InfluenceBound.variance (oddMajority k) = 1 := by
  have hpoint (x : InfluenceBound.Cube (Fin (2*k+1))) : oddMajority k x ^ 2 = 1 := by
    unfold oddMajority
    split <;> norm_num
  simp only [InfluenceBound.variance, oddMajority_mean, sub_zero, hpoint, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, InfluenceBound.Bridge.card_cube]
  exact div_self (by positivity)

/-- Coordinate-j insertion separates one sign from its remaining input. -/
private theorem positiveCount_insert {n : ℕ} (j : Fin (n+1)) (b : Bool)
    (x : InfluenceBound.Cube (Fin n)) :
    positiveCount (j.insertNth b x) = (if b then 0 else 1) + positiveCount x := by
  simpa [positiveCount, Fin.removeNth] using
    (Fin.add_sum_removeNth j (fun i => if (j.insertNth (α := fun _ : Fin (n+1) => Bool) b x i) = true then (0 : ℕ) else 1)).symm

/-- A middle-slice input to the other coordinates is necessary and sufficient for a pivotal flip. -/
theorem oddMajority_flip_square (k : ℕ) (j : Fin (2*k+1)) (b : Bool)
    (x : InfluenceBound.Cube (Fin (2*k))) :
    ((oddMajority k (j.insertNth b x) -
      oddMajority k (InfluenceBound.flipSet (j.insertNth b x) {j}))/2)^2 =
      if positiveCount x = k then 1 else 0 := by
  have hflip : InfluenceBound.flipSet (j.insertNth b x) {j} = j.insertNth (!b) x := by
    funext i
    by_cases h : i = j
    · subst i; simp [InfluenceBound.flipSet]
    · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq h
      simp [InfluenceBound.flipSet, Fin.succAbove_ne]
  rw [hflip]
  cases b <;> simp only [oddMajority, positiveCount_insert] <;> split_ifs <;> norm_num at * <;> omega

/-- Finite subsets biject with signed bit vectors by indicating their positive coordinates. -/
private noncomputable def positiveSubsetEquiv (n : ℕ) :
    Finset (Fin n) ≃ InfluenceBound.Cube (Fin n) where
  toFun s := fun i => decide (i ∉ s)
  invFun x := Finset.univ.filter (fun i => x i = false)
  left_inv s := by ext i; simp
  right_inv x := by funext i; cases h : x i <;> simp [h]

private theorem positiveCount_subset (n : ℕ) (s : Finset (Fin n)) :
    positiveCount (positiveSubsetEquiv n s) = s.card := by
  classical
  have h (i : Fin n) : (if positiveSubsetEquiv n s i then 0 else 1 : ℕ) =
      (if i ∈ s then 1 else 0) := by by_cases hi : i ∈ s <;> simp [positiveSubsetEquiv, hi]
  simp [positiveCount, h]

/-- The number of sign vectors of weight k is n choose k. -/
private theorem count_middle_slice (n k : ℕ) :
    (∑ x : InfluenceBound.Cube (Fin n), if positiveCount x = k then (1 : ℝ) else 0) =
      Nat.choose n k := by
  classical
  calc
    _ = ∑ s : Finset (Fin n), if s.card = k then (1 : ℝ) else 0 :=
      (Fintype.sum_equiv (positiveSubsetEquiv n) _ _
        (fun s => by simp only [positiveCount_subset])).symm
    _ = _ := by simp [Finset.sum_boole]

/-- Each coordinate of majority has influence exactly equal to the middle-binomial mass. -/
theorem oddMajority_influence (k : ℕ) (j : Fin (2*k+1)) :
    InfluenceBound.inflR (oddMajority k) j = (k.centralBinom : ℝ) / 2^(2*k) := by
  classical
  let e := Fin.insertNthEquiv (fun _ : Fin (2*k+1) => Bool) j
  have h : (∑ x, ((oddMajority k x - oddMajority k (InfluenceBound.flipSet x {j}))/2)^2) =
      ∑ t : Bool × InfluenceBound.Cube (Fin (2*k)), if positiveCount t.2 = k then (1:ℝ) else 0 :=
    (Fintype.sum_equiv e _ _ (fun t => (oddMajority_flip_square k j t.1 t.2).symm)).symm
  unfold InfluenceBound.inflR
  rw [h, Fintype.sum_prod_type, Fintype.sum_bool, count_middle_slice]
  simp only [Fintype.card_fin, pow_succ, Nat.centralBinom]
  field_simp; ring

/-- Scaled central-binomial masses satisfy the exact first-order recurrence of §9.3. -/
private theorem scaled_binom_succ (k : ℕ) :
    ((k+1).centralBinom : ℝ) / 2^(2*(k+1)) * (2*(k:ℝ)+2) =
      (k.centralBinom : ℝ) / 2^(2*k) * (2*(k:ℝ)+1) := by
  have h : ((k:ℝ)+1) * ((k+1).centralBinom : ℝ) = 2 * (2*(k:ℝ)+1) * (k.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  rw [show 2*(k+1) = 2*k+2 by omega, pow_add]
  field_simp; nlinarith

/-- The middle-binomial mass squared is at most 1/(2k+1). -/
theorem majority_influence_sq_le (k : ℕ) :
    ((k.centralBinom : ℝ)/2^(2*k))^2 * (2*(k:ℝ)+1) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let a := ((k+1).centralBinom : ℝ)/2^(2*(k+1))
    let b := (k.centralBinom : ℝ)/2^(2*k)
    let x := 2*(k:ℝ)+1
    have hrec : a * (x+1) = b * x := by convert scaled_binom_succ k using 1; dsimp [a,b,x]; ring
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hz : 0 ≤ x*(x+2) := by positivity
    have hb : b^2*x ≤ 1 := ih
    have hprod : (x+1)^2 * (a^2*(x+2)) ≤ (x+1)^2 * 1 := by
      calc
        _ = (a*(x+1))^2*(x+2) := by ring
        _ = (b^2*x)*(x*(x+2)) := by rw [hrec]; ring
        _ ≤ 1 * (x*(x+2)) := mul_le_mul_of_nonneg_right hb hz
        _ ≤ _ := by nlinarith
    have ha := (mul_le_mul_iff_right₀ (show 0 < (x+1)^2 by positivity)).mp hprod
    push_cast
    change a^2 * (2*((k:ℝ)+1)+1) ≤ 1
    convert ha using 1; dsimp [x]; ring

/-- Uniform variance remains one while every majority coordinate has influence at most 1/√(2k+1). -/
theorem oddMajority_influence_le (k : ℕ) (j : Fin (2*k+1)) :
    InfluenceBound.inflR (oddMajority k) j ≤ 1 / Real.sqrt (2*(k:ℝ)+1) := by
  rw [oddMajority_influence, le_div_iff₀ (Real.sqrt_pos.2 (by positivity))]
  have hv := majority_influence_sq_le k
  have hs := Real.sq_sqrt (show 0 ≤ 2*(k:ℝ)+1 by positivity)
  have hp : (0 : ℝ) ≤ k.centralBinom / 2^(2*k) := by positivity
  have hsq : (((k.centralBinom : ℝ) / 2^(2*k))*Real.sqrt (2*(k:ℝ)+1))^2 ≤ 1 := by
    rwa [mul_pow, hs]
  nlinarith [Real.sqrt_nonneg (2*(k:ℝ)+1)]

end Qatlib.Papers.Influence26.Sharpness
