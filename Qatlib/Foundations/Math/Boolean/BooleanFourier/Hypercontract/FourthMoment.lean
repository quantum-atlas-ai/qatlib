/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Math.Boolean.BooleanFourier.KwiseMoments.MomentMatching
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourth moments on the uniform sign cube

The two-point fourth-moment identity tensorizes over the coordinate set. The resulting weighted
Parseval bound implies the Bonami inequality with fourth-moment constant `9^d` at degree
at most `d`. All averages use uniform signs.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Foundations.BooleanFourier.Hypercontract

open CubeExpansion KwiseMoments Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Uniform means preserve inequalities between functions. -/
private theorem mean_mono {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    uniformMean f ≤ uniformMean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

/-- The mean of a pointwise nonnegative function is nonnegative. -/
private theorem mean_nonneg {α : Type*} [Fintype α] {f : α → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ uniformMean f :=
  div_nonneg (sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

/-- Uniform averaging is additive. -/
private theorem mean_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    uniformMean (fun x => f x + g x) = uniformMean f + uniformMean g := by
  simp [uniformMean, sum_add_distrib, add_div]

/-- Scalar multiplication commutes with the uniform mean. -/
private theorem mean_mul {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    uniformMean (fun x => c * f x) = c * uniformMean f := by
  simp [uniformMean, ← mul_sum, mul_div_assoc]

/-- Cauchy–Schwarz for the uniform average, in squared form. -/
private theorem mean_cauchy_schwarz {α : Type*} [Fintype α] (f g : α → ℝ) :
    uniformMean (fun x => f x * g x) ^ 2 ≤
      uniformMean (fun x => f x ^ 2) * uniformMean (fun x => g x ^ 2) := by
  simp only [uniformMean, div_pow, div_mul_div_comm, ← pow_two]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq univ f g) (sq_nonneg _)

/-- Negate exactly one sign, preserving the uniform law. -/
private def flip (i : ι) : SignCube ι ≃ SignCube ι where
  toFun x := Function.update x i (!(x i))
  invFun x := Function.update x i (!(x i))
  left_inv x := by simp [Function.update_idem, Function.update_self]
  right_inv x := by simp [Function.update_idem, Function.update_self]

omit [Fintype ι] in
/-- Characters omitting a coordinate are invariant under its flip. -/
private theorem character_flip {i : ι} {t : Finset ι} (ht : i ∉ t) (x : SignCube ι) :
    character t (flip i x) = character t x := by
  apply prod_congr rfl
  intro j hj
  have hne : j ≠ i := fun he => ht (he ▸ hj)
  exact congrArg boolSign (Function.update_of_ne hne _ _)

omit [Fintype ι] in
/-- Inserting a new index adds its sign as a factor. -/
private theorem character_insert_of_notMem {i : ι} {t : Finset ι} (ht : i ∉ t)
    (x : SignCube ι) : character (insert i t) x = boolSign (x i) * character t x := by
  simp [character, prod_insert ht]

omit [Fintype ι] in
/-- Summation on the subsets of an enlarged support splits according to the new coordinate. -/
private theorem sum_powerset_insert_of_notMem {i : ι} {s : Finset ι} (hi : i ∉ s)
    (g : Finset ι → ℝ) :
    ∑ t ∈ (insert i s).powerset, g t =
      (∑ t ∈ s.powerset, g t) + ∑ t ∈ s.powerset, g (insert i t) := by
  rw [powerset_insert, sum_union, sum_image]
  · intro t ht u hu he
    have h := congrArg (fun v : Finset ι => v.erase i) he
    simpa [erase_insert, notMem_of_mem_powerset_of_notMem ht hi,
      notMem_of_mem_powerset_of_notMem hu hi] using h
  · refine disjoint_left.mpr (fun t ht hu => ?_)
    obtain ⟨u, _, rfl⟩ := mem_image.mp hu
    exact notMem_of_mem_powerset_of_notMem ht hi (mem_insert_self i u)

/-- Pairing assignments that differ at a single coordinate cancels the odd fourth-power terms. -/
private theorem fourth_split (i : ι) (f g h : SignCube ι → ℝ)
    (hf : ∀ x, f x = g x + boolSign (x i) * h x)
    (hg : ∀ x, g (flip i x) = g x) (hh : ∀ x, h (flip i x) = h x) :
    uniformMean (fun x => f x ^ 4) =
      uniformMean (fun x => g x ^ 4) +
        6 * uniformMean (fun x => g x ^ 2 * h x ^ 2) + uniformMean (fun x => h x ^ 4) := by
  have hflip : uniformMean (fun x => f (flip i x) ^ 4) =
      uniformMean (fun x => f x ^ 4) := by
    unfold uniformMean
    rw [show (∑ x, f (flip i x) ^ 4) = ∑ x, f x ^ 4 from
      (flip i).sum_comp (fun x => f x ^ 4)]
  have hpoint (x : SignCube ι) :
      (1 / 2 : ℝ) * (f x ^ 4 + f (flip i x) ^ 4) =
        g x ^ 4 + 6 * (g x ^ 2 * h x ^ 2) + h x ^ 4 := by
    rw [hf x, hf (flip i x), hg x, hh x]
    change (1 / 2 : ℝ) * ((g x + boolSign (x i) * h x) ^ 4 +
      (g x + boolSign (Function.update x i (!(x i)) i) * h x) ^ 4) = _
    rw [Function.update_self]
    cases x i <;> simp [boolSign] <;> ring
  have he := congrArg uniformMean (funext hpoint)
  simp only [mean_mul, mean_add, hflip] at he
  linarith

/-- A polynomial supported on the subsets of `s` satisfies the weighted fourth-moment bound. -/
private theorem fourthMoment_powerset (s : Finset ι) (a : Finset ι → ℝ) :
    uniformMean (fun x => (∑ t ∈ s.powerset, a t * character t x) ^ 4) ≤
      (∑ t ∈ s.powerset, (3 : ℝ) ^ t.card * a t ^ 2) ^ 2 := by
  induction s using Finset.induction_on generalizing a with
  | empty =>
    simp [uniformMean, character, nsmul_eq_mul, mul_div_cancel_left₀, ← pow_mul]
  | insert i s hi ih =>
    let g (x : SignCube ι) := ∑ t ∈ s.powerset, a t * character t x
    let h (x : SignCube ι) := ∑ t ∈ s.powerset, a (insert i t) * character t x
    let A := ∑ t ∈ s.powerset, (3 : ℝ) ^ t.card * a t ^ 2
    let B := ∑ t ∈ s.powerset, (3 : ℝ) ^ t.card * a (insert i t) ^ 2
    have hA : 0 ≤ A := sum_nonneg fun _ _ => by positivity
    have hB : 0 ≤ B := sum_nonneg fun _ _ => by positivity
    have hg : uniformMean (fun x => g x ^ 4) ≤ A ^ 2 := ih a
    have hh : uniformMean (fun x => h x ^ 4) ≤ B ^ 2 := ih (fun t => a (insert i t))
    have hcross : uniformMean (fun x => g x ^ 2 * h x ^ 2) ≤ A * B := by
      apply (sq_le_sq₀ (mean_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_nonneg hA hB)).mp
      calc
        uniformMean (fun x => g x ^ 2 * h x ^ 2) ^ 2 ≤
            uniformMean (fun x => g x ^ 4) * uniformMean (fun x => h x ^ 4) := by
          have hpow (u : SignCube ι → ℝ) :
              uniformMean (fun x => (u x ^ 2) ^ 2) = uniformMean (fun x => u x ^ 4) := by
            congr 1
            funext x
            ring
          rw [← hpow g, ← hpow h]
          exact mean_cauchy_schwarz (fun x => g x ^ 2) (fun x => h x ^ 2)
        _ ≤ (A * B) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul hg hh (mean_nonneg fun x => by positivity) (sq_nonneg A)
    have hf (x : SignCube ι) :
        (∑ t ∈ (insert i s).powerset, a t * character t x) = g x + boolSign (x i) * h x := by
      rw [sum_powerset_insert_of_notMem hi, mul_sum]
      congr 1
      apply sum_congr rfl
      intro t ht
      rw [character_insert_of_notMem (notMem_of_mem_powerset_of_notMem ht hi)]
      ring
    have hgf (b : Finset ι → ℝ) (x : SignCube ι) :
        (∑ t ∈ s.powerset, b t * character t (flip i x)) =
          ∑ t ∈ s.powerset, b t * character t x := by
      apply sum_congr rfl
      intro t ht
      rw [character_flip (notMem_of_mem_powerset_of_notMem ht hi)]
    have hweight : (∑ t ∈ (insert i s).powerset, (3 : ℝ) ^ t.card * a t ^ 2) = A + 3 * B := by
      rw [sum_powerset_insert_of_notMem hi, mul_sum]
      congr 1
      apply sum_congr rfl
      intro t ht
      rw [card_insert_of_notMem (notMem_of_mem_powerset_of_notMem ht hi), pow_succ]
      ring
    rw [fourth_split i _ g h hf (hgf a) (hgf _), hweight]
    nlinarith only [hg, hh, hcross, sq_nonneg B]

/-- The fourth moment is bounded by the square of the Fourier energy weighted by `3^|S|`. -/
theorem fourthMoment_le_weighted (f : SignCube ι → ℝ) :
    uniformMean (fun x => f x ^ 4) ≤
      (∑ s : Finset ι, (3 : ℝ) ^ s.card * coefficient f s ^ 2) ^ 2 := by
  have h := fourthMoment_powerset (univ : Finset ι) (coefficient f)
  rw [powerset_univ] at h
  change uniformMean (fun x => evaluate (coefficient f) x ^ 4) ≤ _ at h
  simpa only [evaluate_coefficient] using h

/-- Bonami's fourth-moment inequality for a polynomial of degree at most `d`. -/
theorem fourthMoment_le (f : SignCube ι → ℝ) {d : ℕ} (hf : DegreeAtMost f d) :
    uniformMean (fun x => f x ^ 4) ≤
      (3 : ℝ) ^ (2 * d) * uniformMean (fun x => f x ^ 2) ^ 2 := by
  apply (fourthMoment_le_weighted f).trans
  rw [pow_mul', ← mul_pow, parseval]
  apply pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) _ 2
  rw [mul_sum]
  apply sum_le_sum
  intro s _
  by_cases hs : s.card ≤ d
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) (sq_nonneg _)
  · simp [hf s (by omega)]

/-- A degree-`d` polynomial has mean absolute value at least its root mean square divided
by `3^d`. The estimate includes the zero and constant functions. -/
theorem mean_abs_ge_rms_div (f : SignCube ι → ℝ) {d : ℕ} (hf : DegreeAtMost f d) :
    Real.sqrt (uniformMean (fun x => f x ^ 2)) / (3 : ℝ) ^ d ≤
      uniformMean (fun x => |f x|) := by
  let A := uniformMean (fun x => |f x|)
  let B := uniformMean (fun x => f x ^ 2)
  let C := uniformMean (fun x => |f x| ^ 3)
  let D := uniformMean (fun x => f x ^ 4)
  have hA : 0 ≤ A := mean_nonneg fun _ => abs_nonneg _
  have hB : 0 ≤ B := mean_nonneg fun _ => sq_nonneg _
  have hBsq : B ^ 2 ≤ A * C := by
    have h := mean_cauchy_schwarz (fun x => Real.sqrt |f x|)
      (fun x => Real.sqrt |f x| * |f x|)
    have hleft (x) : Real.sqrt |f x| * (Real.sqrt |f x| * |f x|) = f x ^ 2 := by
      rw [← mul_assoc, ← pow_two, Real.sq_sqrt (abs_nonneg _), ← pow_two, sq_abs]
    simpa only [hleft, mul_pow, Real.sq_sqrt (abs_nonneg _), ← pow_succ'] using h
  have hCsq : C ^ 2 ≤ B * D := by
    have h := mean_cauchy_schwarz (fun x => |f x|) (fun x => f x ^ 2)
    have hleft (x) : |f x| * f x ^ 2 = |f x| ^ 3 := by
      calc
        |f x| * f x ^ 2 = |f x| * |f x| ^ 2 := by rw [sq_abs]
        _ = |f x| ^ 3 := (pow_succ' _ _).symm
    simpa only [hleft, sq_abs, ← pow_mul] using h
  have hD : D ≤ ((3 : ℝ) ^ d) ^ 2 * B ^ 2 := by
    simpa only [pow_mul'] using fourthMoment_le f hf
  have hpos : 0 < (3 : ℝ) ^ d := by positivity
  apply (div_le_iff₀ hpos).mpr
  change Real.sqrt B ≤ A * (3 : ℝ) ^ d
  rcases hB.eq_or_lt with he | hb
  · rw [← he, Real.sqrt_zero]
    exact mul_nonneg hA hpos.le
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hA hpos.le)).mp
    rw [Real.sq_sqrt hB]
    have hchain : B ^ 4 ≤ A ^ 2 * (((3 : ℝ) ^ d) ^ 2 * B ^ 2) * B := by
      calc
        B ^ 4 = (B ^ 2) ^ 2 := by ring
        _ ≤ (A * C) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hBsq 2
        _ ≤ A ^ 2 * (B * D) := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left hCsq (sq_nonneg _)
        _ ≤ A ^ 2 * (B * (((3 : ℝ) ^ d) ^ 2 * B ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hB) (sq_nonneg _)
        _ = _ := by ring
    apply le_of_mul_le_mul_right _ (pow_pos hb 3)
    calc
      B * B ^ 3 = B ^ 4 := by ring
      _ ≤ A ^ 2 * (((3 : ℝ) ^ d) ^ 2 * B ^ 2) * B := hchain
      _ = (A * (3 : ℝ) ^ d) ^ 2 * B ^ 3 := by ring

end Qatlib.Foundations.BooleanFourier.Hypercontract
