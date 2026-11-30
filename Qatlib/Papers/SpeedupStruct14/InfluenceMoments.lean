/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Influence on the uniform Boolean cube

[AaronsonAmbainis2014], Proposition 32 of
[arXiv:0911.0996v3](https://arxiv.org/pdf/0911.0996v3) relates the first- and second-moment
versions of the bounded-polynomial conjecture. The squared difference is unscaled on the
zero-one cube. Both directions below transfer an assumed uniform witness bound.
-/

@[expose] public section

namespace Qatlib.Papers.SpeedupStruct14

open scoped BigOperators

/-- A point of the Boolean cube, with the uniform counting distribution. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- Uniform average of a real function over a finite type. -/
noncomputable def uniformMean {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card α

/-- Change one coordinate of a cube point to its other value. -/
def flip {n : ℕ} (i : Fin n) (x : Cube n) : Cube n :=
  Function.update x i (!x i)

/-- Restrict a real polynomial to the zero-one cube. -/
noncomputable def onCube {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Cube n) : ℝ :=
  p.eval (fun i => if x i then 1 else 0)

/-- The central absolute moment; orders one and two are the deviations in §7. -/
noncomputable def centralMoment {n : ℕ} (r : ℕ) (f : Cube n → ℝ) : ℝ :=
  uniformMean fun x => |f x - uniformMean f| ^ r

/-- The absolute moment of the finite difference in coordinate i. -/
noncomputable def influence {n : ℕ} (r : ℕ) (f : Cube n → ℝ) (i : Fin n) : ℝ :=
  uniformMean fun x => |f x - f (flip i x)| ^ r

/-- The uniform positive-constant, integral-exponent form of the influence conjecture. -/
def InfluenceBound (r : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ k : ℕ, 0 < k ∧
    ∀ {n d : ℕ}, 0 < n → 0 < d → ∀ (p : MvPolynomial (Fin n) ℝ),
      p.totalDegree ≤ d → (∀ x, onCube p x ∈ Set.Icc 0 1) →
        ∃ i : Fin n, c * (centralMoment r (onCube p) / d) ^ k ≤ influence r (onCube p) i

/-- Averaging preserves the pointwise order. -/
private theorem uniformMean_mono {α : Type*} [Fintype α] {f g : α → ℝ}
    (h : ∀ x, f x ≤ g x) : uniformMean f ≤ uniformMean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

/-- The uniform mean of a constant on a nonempty finite set is the constant. -/
private theorem uniformMean_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    uniformMean (fun _ : α => c) = c := by
  have h : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [uniformMean, h]

/-- The squared uniform mean is bounded by the uniform second moment. -/
private theorem uniformMean_sq_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    (uniformMean f) ^ 2 ≤ uniformMean (fun x => f x ^ 2) := by
  have h : 0 < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hcs
  rw [uniformMean, uniformMean, div_pow, div_le_iff₀ (sq_pos_of_pos h)]
  rw [div_mul_eq_mul_div, le_div_iff₀ h]
  calc
    _ = (∑ x, f x) ^ 2 * (Fintype.card α : ℝ) := rfl
    _ ≤ ((∑ x, f x ^ 2) * (Fintype.card α : ℝ)) * Fintype.card α :=
      mul_le_mul_of_nonneg_right hcs h.le
    _ = _ := by ring

/-- Centered values of a zero-one bounded function differ by at most one. -/
private theorem abs_sub_le_one_of_mem_Icc {a b : ℝ} (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) : |a - b| ≤ 1 := by
  rcases ha with ⟨ha0, ha1⟩
  rcases hb with ⟨hb0, hb1⟩
  rw [abs_le]
  constructor <;> linarith

/-- For a bounded cube function, its variance lies between the squared and unsquared MAD. -/
theorem centralMoment_comparison {n : ℕ} (f : Cube n → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    (centralMoment 1 f) ^ 2 ≤ centralMoment 2 f ∧ centralMoment 2 f ≤ centralMoment 1 f := by
  have hmean : uniformMean f ∈ Set.Icc 0 1 := by
    refine ⟨?_, ?_⟩
    · rw [← uniformMean_const (α := Cube n) 0]
      exact uniformMean_mono fun x => (hf x).1
    · rw [← uniformMean_const (α := Cube n) 1]
      exact uniformMean_mono fun x => (hf x).2
  simp only [centralMoment, pow_one]
  refine ⟨uniformMean_sq_le _, uniformMean_mono fun x => ?_⟩
  have h := abs_sub_le_one_of_mem_Icc (hf x) hmean
  nlinarith [mul_nonneg (abs_nonneg (f x - uniformMean f)) (sub_nonneg.mpr h)]

/-- For a bounded cube function, squared influence lies between the squared and unsquared
first-moment influence. -/
theorem influence_comparison {n : ℕ} (f : Cube n → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc 0 1) (i : Fin n) :
    (influence 1 f i) ^ 2 ≤ influence 2 f i ∧ influence 2 f i ≤ influence 1 f i := by
  simp only [influence, pow_one]
  refine ⟨uniformMean_sq_le _, uniformMean_mono fun x => ?_⟩
  have h := abs_sub_le_one_of_mem_Icc (hf x) (hf (flip i x))
  nlinarith [mul_nonneg (abs_nonneg (f x - f (flip i x))) (sub_nonneg.mpr h)]

/-- Every central absolute moment is nonnegative. -/
private theorem centralMoment_nonneg {n : ℕ} (r : ℕ) (f : Cube n → ℝ) :
    0 ≤ centralMoment r f := by
  unfold centralMoment uniformMean
  positivity

/-- A first-moment witness bound implies a second-moment witness bound. -/
theorem influenceBound_two_of_one (h : InfluenceBound 1) : InfluenceBound 2 := by
  obtain ⟨c, hc, k, hk, h⟩ := h
  refine ⟨c ^ 2, sq_pos_of_pos hc, k * 2, by omega, ?_⟩
  intro n d hn hd p hp hf
  obtain ⟨i, hi⟩ := h hn hd p hp hf
  refine ⟨i, ?_⟩
  have hvar := (centralMoment_comparison (onCube p) hf).2
  have hdiv := div_le_div_of_nonneg_right hvar (Nat.cast_nonneg d)
  have hpow := pow_le_pow_left₀ (div_nonneg (centralMoment_nonneg 2 (onCube p))
    (Nat.cast_nonneg d)) hdiv k
  have hle := (mul_le_mul_of_nonneg_left hpow hc.le).trans hi
  have hbase := div_nonneg (centralMoment_nonneg 2 (onCube p)) (Nat.cast_nonneg d)
  have hsq := pow_le_pow_left₀ (mul_nonneg hc.le (pow_nonneg hbase _)) hle 2
  rw [mul_pow, ← pow_mul] at hsq
  exact hsq.trans (influence_comparison (onCube p) hf i).1

/-- A second-moment witness bound implies a first-moment witness bound. -/
theorem influenceBound_one_of_two (h : InfluenceBound 2) : InfluenceBound 1 := by
  obtain ⟨c, hc, k, hk, h⟩ := h
  refine ⟨c, hc, 2 * k, by omega, ?_⟩
  intro n d hn hd p hp hf
  obtain ⟨i, hi⟩ := h hn hd p hp hf
  refine ⟨i, ?_⟩
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hvar := (centralMoment_comparison (onCube p) hf).1
  have hdiv : (centralMoment 1 (onCube p) / d) ^ 2 ≤ centralMoment 2 (onCube p) / d := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hd0)]
    calc
      _ ≤ centralMoment 2 (onCube p) := hvar
      _ = (centralMoment 2 (onCube p) / d) * d := (div_mul_cancel₀ _ hd0.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith)
        (div_nonneg (centralMoment_nonneg 2 (onCube p)) hd0.le)
  rw [pow_mul]
  have hpow := pow_le_pow_left₀ (sq_nonneg _) hdiv k
  exact (mul_le_mul_of_nonneg_left hpow hc.le).trans
    (hi.trans (influence_comparison (onCube p) hf i).2)

/-- Proposition 32: the first- and second-moment formulations are equivalent. -/
theorem influenceBound_one_iff_two : InfluenceBound 1 ↔ InfluenceBound 2 :=
  ⟨influenceBound_two_of_one, influenceBound_one_of_two⟩

end Qatlib.Papers.SpeedupStruct14
