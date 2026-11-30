/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaging and influence on the uniform cube

[Turturean2026], §8 of [arXiv:2611.09773v1](https://arxiv.org/pdf/2611.09773v1).
We prove the averaging argument and its normalization, taking the mean-increment
estimate of Theorem 7.10 as an explicit premise. The bound specialized to degree
parameters also takes the row-cost and total-increment estimates as premises.
-/

@[expose] public section

namespace Qatlib.Papers.Influence26

open scoped BigOperators

/-- Boolean coordinates encode the signed cube by false ↦ +1 and true ↦ −1. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- The cube carries the uniform counting distribution. -/
noncomputable def uniformMean {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card (Cube n)

/-- The number of points supporting the uniform distribution. -/
theorem card_cube (n : ℕ) : Fintype.card (Cube n) = 2 ^ n := by
  simp [Cube]

/-- Flip one signed coordinate. -/
def flip {n : ℕ} (j : Fin n) (x : Cube n) : Cube n :=
  fun i => if i = j then !x i else x i

/-- The set of differing coordinates between two cube points. -/
def differences {n : ℕ} (x y : Cube n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i ≠ y i)

/-- The row witnesses from Definition 2.3, expressed using difference sets. -/
def HasRows {n : ℕ} (K : ℝ) (f : Cube n → ℝ) : Prop :=
  ∃ row : Cube n → Fin n → ℝ, ∀ x,
    (∀ i, 0 ≤ row x i) ∧ (∑ i, row x i) ≤ K ∧
      ∀ y, |f x - f y| ≤ ∑ i ∈ differences x y, row x i

/-- Centered second moment of a cube function. -/
noncomputable def variance {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  uniformMean fun x => (f x - uniformMean f) ^ 2

/-- Signed-cube influence uses half of the coordinate difference before squaring. -/
noncomputable def influence {n : ℕ} (f : Cube n → ℝ) (i : Fin n) : ℝ :=
  uniformMean fun x => ((f x - f (flip i x)) / 2) ^ 2

/-- The mean absolute coordinate increment uses the entire difference. -/
noncomputable def increment {n : ℕ} (f : Cube n → ℝ) (i : Fin n) : ℝ :=
  uniformMean fun x => |f x - f (flip i x)|

/-- The sum of mean absolute increments over the coordinates. -/
noncomputable def totalIncrement {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ∑ i, increment f i

/-- Average a function over one coordinate, as in §8.1. -/
noncomputable def average {n : ℕ} (j : Fin n) (f : Cube n → ℝ) : Cube n → ℝ :=
  fun x => (f x + f (flip j x)) / 2

variable {n : ℕ}

/-- Flipping a coordinate twice returns the same point. -/
theorem flip_involutive (j : Fin n) : Function.Involutive (flip j) := by
  intro x
  funext i
  by_cases h : i = j <;> simp [flip, h]

/-- The coordinate flips commute, including when their indices coincide. -/
theorem flip_comm (i j : Fin n) (x : Cube n) : flip i (flip j x) = flip j (flip i x) := by
  by_cases hij : i = j
  · subst j
    rfl
  · funext k
    by_cases hi : k = i
    · subst k
      simp [flip, hij]
    · by_cases hj : k = j
      · subst k
        simp [flip, hi]
      · simp [flip, hi, hj]

/-- Simultaneously flipping the same coordinate preserves the difference set. -/
theorem differences_flip (i : Fin n) (x y : Cube n) :
    differences (flip i x) (flip i y) = differences x y := by
  apply Finset.ext
  intro k
  simp only [differences, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : k = i <;> simp [flip, h]

/-- A single flip creates a singleton difference set. -/
theorem differences_single_flip (i : Fin n) (x : Cube n) : differences x (flip i x) = {i} := by
  apply Finset.ext
  intro j
  by_cases h : j = i
  · subst j
    simp [differences, flip]
  · simp [differences, flip, h]

/-- The mean preserves pointwise inequalities. -/
private theorem mean_mono {f g : Cube n → ℝ} (h : ∀ x, f x ≤ g x) :
    uniformMean f ≤ uniformMean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

/-- The mean of a constant is that constant. -/
private theorem mean_const (c : ℝ) : uniformMean (fun _ : Cube n => c) = c := by
  simp [uniformMean]

/-- The mean commutes with addition. -/
private theorem mean_add (f g : Cube n → ℝ) :
    uniformMean (fun x => f x + g x) = uniformMean f + uniformMean g := by
  simp only [uniformMean, Finset.sum_add_distrib]
  ring

/-- The mean commutes with multiplication by a constant. -/
private theorem mean_mul (a : ℝ) (f : Cube n → ℝ) :
    uniformMean (fun x => a * f x) = a * uniformMean f := by
  unfold uniformMean
  rw [← Finset.mul_sum]
  ring

/-- The mean commutes with division by a constant. -/
private theorem mean_div (f : Cube n → ℝ) (a : ℝ) :
    uniformMean (fun x => f x / a) = uniformMean f / a := by
  unfold uniformMean
  rw [← Finset.sum_div]
  ring

/-- A coordinate flip preserves uniform mean. -/
theorem mean_flip (j : Fin n) (f : Cube n → ℝ) :
    uniformMean (fun x => f (flip j x)) = uniformMean f := by
  unfold uniformMean
  congr 1
  let e : Cube n ≃ Cube n := ⟨flip j, flip j, flip_involutive j, flip_involutive j⟩
  exact Fintype.sum_equiv e (fun x => f (flip j x)) f (fun _ => rfl)

/-- An absolute coordinate increment is nonnegative. -/
theorem increment_nonneg (f : Cube n → ℝ) (j : Fin n) : 0 ≤ increment f j := by
  unfold increment uniformMean
  positivity

/-- The mean is unchanged by averaging a coordinate. -/
theorem mean_average (j : Fin n) (f : Cube n → ℝ) : uniformMean (average j f) = uniformMean f := by
  unfold average
  rw [mean_div, mean_add, mean_flip]
  ring

/-- Exact variance loss in Lemma 8.1(i), with the source's half-difference influence. -/
theorem variance_average (j : Fin n) (f : Cube n → ℝ) :
    variance f = variance (average j f) + influence f j := by
  have hpoint :
      (fun x => (f x - uniformMean f) ^ 2 + (f (flip j x) - uniformMean f) ^ 2) =
      (fun x => 2 * (average j f x - uniformMean f) ^ 2 +
        2 * ((f x - f (flip j x)) / 2) ^ 2) := by
    funext x
    unfold average
    ring
  have h := congrArg uniformMean hpoint
  rw [mean_add, mean_add, mean_flip j (fun x => (f x - uniformMean f) ^ 2),
    mean_mul, mean_mul] at h
  unfold variance influence
  rw [mean_average]
  linarith only [h]

/-- Uniform variance is nonnegative. -/
theorem variance_nonneg (f : Cube n → ℝ) : 0 ≤ variance f := by
  unfold variance uniformMean
  positivity

/-- Squared coordinate differences have nonnegative uniform mean. -/
theorem influence_nonneg (f : Cube n → ℝ) (j : Fin n) : 0 ≤ influence f j := by
  unfold influence uniformMean
  positivity

/-- Coordinate averaging never increases a second-moment influence. -/
theorem influence_average_le (i j : Fin n) (f : Cube n → ℝ) :
    influence (average i f) j ≤ influence f j := by
  let Δ := fun x => (f x - f (flip j x)) / 2
  calc
    influence (average i f) j ≤ uniformMean (fun x => (Δ x ^ 2 + Δ (flip i x) ^ 2) / 2) := by
      unfold influence
      apply mean_mono
      intro x
      have hdiff : (average i f x - average i f (flip j x)) / 2 =
          (Δ x + Δ (flip i x)) / 2 := by
        simp only [average, Δ, flip_comm i j x]
        ring
      rw [hdiff]
      nlinarith only [sq_nonneg (Δ x - Δ (flip i x))]
    _ = influence f j := by
      rw [mean_div, mean_add, mean_flip i (fun x => Δ x ^ 2)]
      unfold influence Δ
      ring

/-- Coordinate averaging never increases a mean absolute increment. -/
theorem increment_average_le (i j : Fin n) (f : Cube n → ℝ) :
    increment (average i f) j ≤ increment f j := by
  let Δ := fun x => f x - f (flip j x)
  calc
    increment (average i f) j ≤ uniformMean (fun x => (|Δ x| + |Δ (flip i x)|) / 2) := by
      unfold increment
      apply mean_mono
      intro x
      have hdiff : average i f x - average i f (flip j x) = (Δ x + Δ (flip i x)) / 2 := by
        simp only [average, Δ, flip_comm i j x]
        ring
      rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
    _ = increment f j := by
      rw [mean_div, mean_add, mean_flip i (fun x => |Δ x|)]
      unfold increment Δ
      ring

/-- The averaged coordinate has zero mean absolute increment. -/
theorem increment_average_self (i : Fin n) (f : Cube n → ℝ) :
    increment (average i f) i = 0 := by
  have h (x : Cube n) : average i f x = average i f (flip i x) := by
    unfold average
    rw [flip_involutive i x, add_comm]
  have hzero : (fun x => |average i f x - average i f (flip i x)|) = (fun _ => 0) := by
    funext x
    rw [h x, sub_self, abs_zero]
  rw [increment, hzero, mean_const]

/-- Averaging the row at a point and the row at its flip preserves the row-cost bound. -/
theorem rows_average (i : Fin n) {f : Cube n → ℝ} {K : ℝ} (hf : HasRows K f) :
    HasRows K (average i f) := by
  obtain ⟨row, hrow⟩ := hf
  refine ⟨fun x j => (row x j + row (flip i x) j) / 2, fun x => ⟨?_, ?_, ?_⟩⟩
  · intro j
    exact div_nonneg (add_nonneg ((hrow x).1 j) ((hrow (flip i x)).1 j)) (by norm_num)
  · rw [← Finset.sum_div, Finset.sum_add_distrib]
    linarith only [(hrow x).2.1, (hrow (flip i x)).2.1]
  · intro y
    have hx := (hrow x).2.2 y
    have hy := (hrow (flip i x)).2.2 (flip i y)
    rw [differences_flip] at hy
    have hdiff : average i f x - average i f y =
        ((f x - f y) + (f (flip i x) - f (flip i y))) / 2 := by
      unfold average
      ring
    rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← Finset.sum_div,
      Finset.sum_add_distrib]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hx hy)) (by norm_num)

/-- Finite averaging preserves the row bound and can lose at most the removed influences. -/
theorem exists_coordinate_average (removed : Finset (Fin n)) (f : Cube n → ℝ) (K : ℝ)
    (hf : HasRows K f) :
    ∃ h : Cube n → ℝ, HasRows K h ∧
      variance f ≤ variance h + ∑ i ∈ removed, influence f i ∧
      (∀ i, influence h i ≤ influence f i ∧ increment h i ≤ increment f i) ∧
      ∀ i ∈ removed, increment h i = 0 := by
  induction removed using Finset.induction_on with
  | empty => exact ⟨f, hf, by simp, fun _ => ⟨le_rfl, le_rfl⟩, by simp⟩
  | insert j removed hj ih =>
    obtain ⟨h, hrows, hvar, hpoint, hzero⟩ := ih
    refine ⟨average j h, rows_average j hrows, ?_, ?_, ?_⟩
    · rw [Finset.sum_insert hj]
      linarith only [hvar, variance_average j h, (hpoint j).1]
    · intro i
      exact ⟨(influence_average_le j i h).trans (hpoint i).1,
        (increment_average_le j i h).trans (hpoint i).2⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact increment_average_self i h
      · exact le_antisymm ((increment_average_le j i h).trans_eq (hzero i hi))
          (increment_nonneg _ _)

/-- Every row-cost bound also bounds the sum of mean absolute increments. -/
theorem totalIncrement_le_of_rows {f : Cube n → ℝ} {K : ℝ} (hf : HasRows K f) :
    totalIncrement f ≤ K := by
  obtain ⟨row, hrow⟩ := hf
  calc
    totalIncrement f = uniformMean (fun x => ∑ i, |f x - f (flip i x)|) := by
      simp only [totalIncrement, increment, uniformMean, ← Finset.sum_div]
      rw [Finset.sum_comm]
    _ ≤ uniformMean (fun _ : Cube n => K) := by
      apply mean_mono
      intro x
      apply le_trans (Finset.sum_le_sum (fun i _ => ?_)) (hrow x).2.1
      simpa only [differences_single_flip, Finset.sum_singleton] using (hrow x).2.2 (flip i x)
    _ = K := mean_const K

/-- The squared mean-increment estimate of Theorem 7.10, used as a premise. -/
def MeanIncrementEstimate (n : ℕ) : Prop :=
  ∀ (f : Cube n → ℝ) (K : ℝ), HasRows K f → 0 < variance f →
    ∃ j : Fin n, variance f ^ 3 ≤ 36 * K ^ 4 * increment f j ^ 2

/-- A positive variance forces the coordinate from the mean-increment estimate to be nonzero. -/
private theorem increment_pos_of_estimate {f : Cube n → ℝ} {K : ℝ} {j : Fin n}
    (hv : 0 < variance f) (hj : variance f ^ 3 ≤ 36 * K ^ 4 * increment f j ^ 2) :
    0 < increment f j := by
  by_contra! hz
  have hzero := le_antisymm hz (increment_nonneg f j)
  rw [hzero] at hj
  simp at hj
  exact (not_le_of_gt (pow_pos hv 3)) hj

/-- The light-coordinate argument proves the squared influence bound in Theorem 8.3
from the mean-increment estimate. -/
theorem influence_squared_of_mean_increment (estimate : MeanIncrementEstimate n)
    (f : Cube n → ℝ) (K : ℝ) (hf : HasRows K f) (hv : 0 < variance f) :
    ∃ j : Fin n, 3 * variance f ^ 5 ≤
      3125 * totalIncrement f ^ 2 * K ^ 4 * influence f j ^ 2 := by
  classical
  let V := variance f
  let L := totalIncrement f
  have hV : 0 < V := hv
  obtain ⟨j₀, hj₀⟩ := estimate f K hf hv
  have hL : 0 < L := (increment_pos_of_estimate hv hj₀).trans_le
    (Finset.single_le_sum (s := Finset.univ) (fun i _ => increment_nonneg f i) (Finset.mem_univ j₀))
  let light := (Finset.univ : Finset (Fin n)).filter fun i =>
    5 * L * influence f i < 2 * V * increment f i
  have hmass : (∑ i ∈ light, influence f i) ≤ (2 / 5) * V := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 5 * L by positivity)
    calc
      5 * L * (∑ i ∈ light, influence f i) ≤ 2 * V * (∑ i ∈ light, increment f i) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i hi
        exact (Finset.mem_filter.mp hi).2.le
      _ ≤ 2 * V * L := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ light)
          (fun i _ _ => increment_nonneg f i)) (by positivity)
      _ = 5 * L * ((2 / 5) * V) := by ring
  obtain ⟨h, hrows, hvar, hpoint, hzero⟩ := exists_coordinate_average light f K hf
  have hvh : (3 / 5) * V ≤ variance h := by
    change V ≤ variance h + ∑ i ∈ light, influence f i at hvar
    linarith only [hvar, hmass]
  have hvhpos : 0 < variance h := (by positivity : 0 < (3 / 5) * V).trans_le hvh
  obtain ⟨j, hj⟩ := estimate h K hrows hvhpos
  have hjpos := increment_pos_of_estimate hvhpos hj
  have hnot : j ∉ light := fun hjmem => (ne_of_gt hjpos) (hzero j hjmem)
  have hnonlight : 2 * V * increment f j ≤ 5 * L * influence f j := by
    by_contra! hh
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
  have hweighted : 2 * V * increment h j ≤ 5 * L * influence f j :=
    (mul_le_mul_of_nonneg_left (hpoint j).2 (by positivity)).trans hnonlight
  have hsq := pow_le_pow_left₀
    (show 0 ≤ 2 * V * increment h j from
      mul_nonneg (by positivity) (increment_nonneg h j)) hweighted 2
  have hcube := (pow_le_pow_left₀ (by positivity) hvh 3).trans hj
  refine ⟨j, ?_⟩
  change 3 * V ^ 5 ≤ 3125 * L ^ 2 * K ^ 4 * influence f j ^ 2
  calc
    3 * V ^ 5 = (125 / 36) * (((3 / 5) * V) ^ 3 * (2 * V) ^ 2) := by ring
    _ ≤ (125 / 36) * ((36 * K ^ 4 * increment h j ^ 2) * (2 * V) ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcube (sq_nonneg _)) (by norm_num)
    _ = (125 / 36) * (36 * K ^ 4 * (2 * V * increment h j) ^ 2) := by ring
    _ ≤ (125 / 36) * (36 * K ^ 4 * (5 * L * influence f j) ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity)) (by norm_num)
    _ = _ := by ring

/-- Theorem 1.1's signed-cube constant follows from the specified row and increment bounds. -/
theorem signed_influence_bound (estimate : MeanIncrementEstimate n)
    (f : Cube n → ℝ) (d : ℝ) (hd : 0 < d) (hv : 0 < variance f)
    (hrows : HasRows (Real.pi ^ 2 * d ^ 2) f) (hL : totalIncrement f ≤ 4 * d ^ 2) :
    ∃ j : Fin n, Real.sqrt 15 * variance f ^ 2 * Real.sqrt (variance f) /
        (500 * Real.pi ^ 4 * d ^ 6) ≤ influence f j := by
  obtain ⟨j, hj⟩ := influence_squared_of_mean_increment estimate f _ hrows hv
  have hL₀ : 0 ≤ totalIncrement f := Finset.sum_nonneg fun i _ => increment_nonneg f i
  have hcoeff := pow_le_pow_left₀ hL₀ hL 2
  have hsq : 3 * variance f ^ 5 ≤ 50000 * Real.pi ^ 8 * d ^ 12 * influence f j ^ 2 := by
    calc
      _ ≤ 3125 * totalIncrement f ^ 2 * (Real.pi ^ 2 * d ^ 2) ^ 4 * influence f j ^ 2 := hj
      _ ≤ 3125 * (4 * d ^ 2) ^ 2 * (Real.pi ^ 2 * d ^ 2) ^ 4 * influence f j ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcoeff (by norm_num)) (by positivity)) (sq_nonneg _)
      _ = _ := by ring
  refine ⟨j, (div_le_iff₀ (by positivity : 0 < 500 * Real.pi ^ 4 * d ^ 6)).mpr ?_⟩
  have hi := influence_nonneg f j
  apply le_of_sq_le_sq _ (by positivity)
  calc
    (Real.sqrt 15 * variance f ^ 2 * Real.sqrt (variance f)) ^ 2 =
        (Real.sqrt 15) ^ 2 * variance f ^ 4 * (Real.sqrt (variance f)) ^ 2 := by ring
    _ = 5 * (3 * variance f ^ 5) := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15), Real.sq_sqrt hv.le]
      ring
    _ ≤ 5 * (50000 * Real.pi ^ 8 * d ^ 12 * influence f j ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ = _ := by ring

/-- On a nonempty coordinate set, the signed estimate also covers zero variance. -/
theorem signed_influence_bound_of_nonempty (estimate : MeanIncrementEstimate n)
    (hn : 0 < n) (f : Cube n → ℝ) (d : ℝ) (hd : 0 < d)
    (hrows : HasRows (Real.pi ^ 2 * d ^ 2) f) (hL : totalIncrement f ≤ 4 * d ^ 2) :
    ∃ j : Fin n, Real.sqrt 15 * variance f ^ 2 * Real.sqrt (variance f) /
        (500 * Real.pi ^ 4 * d ^ 6) ≤ influence f j := by
  by_cases hv : 0 < variance f
  · exact signed_influence_bound estimate f d hd hv hrows hL
  · have hzero := le_antisymm (le_of_not_gt hv) (variance_nonneg f)
    exact ⟨⟨0, hn⟩, by simpa [hzero] using influence_nonneg f ⟨0, hn⟩⟩

/-- Output shift in Corollary 1.2, with the coordinate relabeling implicit in the Boolean cube. -/
noncomputable def toSigned (f : Cube n → ℝ) : Cube n → ℝ :=
  fun x => 2 * f x - 1

/-- The original zero-one influence uses the entire coordinate difference. -/
noncomputable def zeroOneInfluence (f : Cube n → ℝ) (j : Fin n) : ℝ :=
  uniformMean fun x => (f x - f (flip j x)) ^ 2

/-- The mean transforms by the same affine shift as the outputs. -/
private theorem mean_to_signed (f : Cube n → ℝ) :
    uniformMean (toSigned f) = 2 * uniformMean f - 1 := by
  unfold toSigned
  simp only [sub_eq_add_neg]
  rw [mean_add (fun x => 2 * f x) (fun _ => -1), mean_mul, mean_const]

/-- Passing to signed outputs multiplies variance by four. -/
theorem variance_to_signed (f : Cube n → ℝ) : variance (toSigned f) = 4 * variance f := by
  rw [variance, variance, mean_to_signed,
    ← mean_mul 4 (fun x => (f x - uniformMean f) ^ 2)]
  apply congrArg uniformMean
  funext x
  unfold toSigned
  ring

/-- The output scale of two cancels the signed-cube half difference exactly. -/
theorem influence_to_signed (f : Cube n → ℝ) (j : Fin n) :
    influence (toSigned f) j = zeroOneInfluence f j := by
  unfold influence zeroOneInfluence
  apply congrArg uniformMean
  funext x
  unfold toSigned
  ring

/-- Expanding the centered square expresses the variance via the raw second moment. -/
private theorem variance_eq_second_moment (f : Cube n → ℝ) :
    variance f = uniformMean (fun x => f x ^ 2) - (uniformMean f) ^ 2 := by
  have h :
      (fun x => (f x - uniformMean f) ^ 2) =
      (fun x => f x ^ 2 + ((-2 * uniformMean f) * f x + (uniformMean f) ^ 2)) := by
    funext x
    ring
  unfold variance
  rw [h, mean_add, mean_add, mean_mul, mean_const]
  ring

/-- Zero-one bounded functions have variance at most a quarter. -/
theorem variance_le_quarter (f : Cube n → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    variance f ≤ 1 / 4 := by
  have h := mean_mono (f := fun x => f x ^ 2) (g := f) fun x =>
    show f x ^ 2 ≤ f x by nlinarith only [mul_nonneg (hf x).1 (sub_nonneg.mpr (hf x).2)]
  rw [variance_eq_second_moment]
  nlinarith only [h, sq_nonneg (uniformMean f - 1 / 2)]

/-- The signed-cube estimate gives the correctly normalized constant of Corollary 1.2. -/
theorem zero_one_influence_bound (estimate : MeanIncrementEstimate n)
    (f : Cube n → ℝ) (d : ℝ) (hd : 0 < d) (hv : 0 < variance f)
    (hrows : HasRows (Real.pi ^ 2 * d ^ 2) (toSigned f))
    (hL : totalIncrement (toSigned f) ≤ 4 * d ^ 2) :
    ∃ j : Fin n, 8 * Real.sqrt 15 * variance f ^ 2 * Real.sqrt (variance f) /
        (125 * Real.pi ^ 4 * d ^ 6) ≤ zeroOneInfluence f j := by
  have hv' : 0 < variance (toSigned f) := by
    rw [variance_to_signed]
    positivity
  obtain ⟨j, hj⟩ := signed_influence_bound estimate (toSigned f) d hd hv' hrows hL
  rw [influence_to_signed, variance_to_signed, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at hj
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4] at hj
  refine ⟨j, ?_⟩
  convert hj using 1
  field_simp [Real.pi_ne_zero, hd.ne']
  ring

/-- The explicit zero-one coefficient dominates the seventh-power bound on the allowed range. -/
theorem seventh_power_le (v d : ℝ) (hv : 0 < v) (hquarter : v ≤ 1 / 4) (hd : 1 ≤ d) :
    (v / d) ^ 7 ≤ 8 * Real.sqrt 15 * v ^ 2 * Real.sqrt v / (125 * Real.pi ^ 4 * d ^ 6) := by
  have hd₀ : 0 < d := lt_of_lt_of_le (by norm_num) hd
  have hπ : Real.pi ^ 4 ≤ 100 :=
    (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 4).trans (by norm_num)
  have h15 : (7 / 2 : ℝ) ≤ Real.sqrt 15 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hsv : Real.sqrt v ≤ 1 / 2 := by
    calc
      Real.sqrt v ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := Real.sqrt_sq (by norm_num)
  have hpow : v ^ 4 * Real.sqrt v ≤ 1 / 512 := by
    calc
      _ ≤ (1 / 4 : ℝ) ^ 4 * (1 / 2) :=
        mul_le_mul (pow_le_pow_left₀ hv.le hquarter _) hsv (Real.sqrt_nonneg _)
          (by norm_num)
      _ = _ := by norm_num
  have hsmall : 125 * Real.pi ^ 4 * (v ^ 4 * Real.sqrt v) ≤ 8 * Real.sqrt 15 * d := by
    calc
      _ ≤ (125 : ℝ) * 100 * (1 / 512) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hπ (by norm_num)) hpow (by positivity)
          (by norm_num)
      _ ≤ 8 * (7 / 2 : ℝ) := by norm_num
      _ ≤ 8 * Real.sqrt 15 * d := by
        simpa only [mul_one] using mul_le_mul
          (mul_le_mul_of_nonneg_left h15 (by norm_num)) hd (by norm_num) (by positivity)
  have hfactor : v ^ 7 * (125 * Real.pi ^ 4) ≤
      8 * Real.sqrt 15 * v ^ 2 * Real.sqrt v * d := by
    calc
      _ = (v ^ 2 * Real.sqrt v) * (125 * Real.pi ^ 4 * (v ^ 4 * Real.sqrt v)) := by
        calc
          _ = 125 * Real.pi ^ 4 * v ^ 6 * (Real.sqrt v) ^ 2 := by rw [Real.sq_sqrt hv.le]; ring
          _ = _ := by ring
      _ ≤ (v ^ 2 * Real.sqrt v) * (8 * Real.sqrt 15 * d) :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = _ := by ring
  rw [div_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ = (v ^ 7 * (125 * Real.pi ^ 4)) * d ^ 6 := by ring
    _ ≤ (8 * Real.sqrt 15 * v ^ 2 * Real.sqrt v * d) * d ^ 6 :=
      mul_le_mul_of_nonneg_right hfactor (by positivity)
    _ = _ := by ring

/-- The seventh-power influence conclusion under the three stated estimates. -/
theorem zero_one_seventh_power_bound (estimate : MeanIncrementEstimate n)
    (f : Cube n → ℝ) (d : ℝ) (hd : 1 ≤ d) (hv : 0 < variance f)
    (hf : ∀ x, f x ∈ Set.Icc 0 1)
    (hrows : HasRows (Real.pi ^ 2 * d ^ 2) (toSigned f))
    (hL : totalIncrement (toSigned f) ≤ 4 * d ^ 2) :
    ∃ j : Fin n, (variance f / d) ^ 7 ≤ zeroOneInfluence f j := by
  obtain ⟨j, hj⟩ := zero_one_influence_bound estimate f d
    (lt_of_lt_of_le (by norm_num) hd) hv hrows hL
  exact ⟨j, (seventh_power_le (variance f) d hv (variance_le_quarter f hf) hd).trans hj⟩

end Qatlib.Papers.Influence26
