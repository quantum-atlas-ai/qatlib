/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Relative interval-mass errors for coherent innovation labels

A two-sided relative bound yields a squared amplitude error linear in
the number of independent labels. The normalization step works directly
with unnormalized interval masses.
-/

namespace Qatlib.Concepts.FiniteProb.GaussianBounds

open scoped BigOperators

/-- A two-sided relative error bound controls the squared difference of square roots. -/
private theorem relative_sqrt_squared_le (p q tau : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (htau : 0 ≤ tau)
    (hl : p ≤ (1 + tau) * q) (hu : q ≤ (1 + tau) * p) :
    (Real.sqrt p - Real.sqrt q) ^ 2 ≤ tau ^ 2 * p := by
  have hfactor : 0 ≤ 1 + tau := by linarith only [htau]
  have hfactorSq : 1 + tau ≤ (1 + tau) ^ 2 := by
    nlinarith only [htau, sq_nonneg tau]
  have hsqrt (x y : ℝ) (hy : 0 ≤ y) (hxy : x ≤ (1 + tau) * y) :
      Real.sqrt x ≤ (1 + tau) * Real.sqrt y := by
    apply (Real.sqrt_le_left (mul_nonneg hfactor (Real.sqrt_nonneg _))).mpr
    calc
      _ ≤ (1 + tau) * y := hxy
      _ ≤ (1 + tau) ^ 2 * y := mul_le_mul_of_nonneg_right hfactorSq hy
      _ = _ := by rw [mul_pow, Real.sq_sqrt hy]
  have habs : |Real.sqrt p - Real.sqrt q| ≤ tau * Real.sqrt p := by
    rcases le_total p q with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.sqrt_le_sqrt h))]
      have hscaled := hsqrt q p hp hu
      nlinarith only [hscaled]
    · have hs := Real.sqrt_le_sqrt h
      rw [abs_of_nonneg (sub_nonneg.mpr hs)]
      have hscaled := hsqrt p q hq hl
      have hmono := mul_le_mul_of_nonneg_left hs htau
      nlinarith only [hscaled, hmono]
  simpa only [sq_abs, mul_pow, Real.sq_sqrt hp] using
    pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- Relative errors in normalized label masses yield a squared error
linear in the number of independent labels, with the positive
square-root convention for each product amplitude. -/
public theorem relative_mass_product_amplitude_error_le
    {I : Type*} [Fintype I] (p q : I → ℝ) (tau : ℝ) (K : ℕ)
    (htau : 0 ≤ tau) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hPMass : ∑ i, p i = 1) (hQMass : ∑ i, q i = 1)
    (hLower : ∀ i, p i ≤ (1 + tau) * q i)
    (hUpper : ∀ i, q i ≤ (1 + tau) * p i) :
    (∑ f : Fin K → I, ((∏ j, Real.sqrt (p (f j))) - ∏ j, Real.sqrt (q (f j))) ^ 2) ≤
      (K : ℝ) * tau ^ 2 := by
  classical
  let a (i : I) := Real.sqrt (p i)
  let b (i : I) := Real.sqrt (q i)
  let A := ∑ i, a i * b i
  have ha (i : I) : a i ^ 2 = p i := Real.sq_sqrt (hp i)
  have hb (i : I) : b i ^ 2 = q i := Real.sq_sqrt (hq i)
  have hSplit (u v : ℝ) : (u - v) ^ 2 = u ^ 2 + v ^ 2 - 2 * (u * v) := by ring
  have hSingle : (∑ i, (a i - b i) ^ 2) = 2 * (1 - A) := by
    simp_rw [hSplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ha, hb, hPMass, hQMass]
    change 1 + 1 - 2 * A = 2 * (1 - A)
    ring
  have hSingleBound : 2 * (1 - A) ≤ tau ^ 2 := by
    rw [← hSingle]
    calc
      _ ≤ ∑ i, tau ^ 2 * p i :=
        Finset.sum_le_sum fun i _ =>
          relative_sqrt_squared_le (p i) (q i) tau (hp i) (hq i) htau (hLower i) (hUpper i)
      _ = _ := by rw [← Finset.mul_sum, hPMass, mul_one]
  have hA0 : 0 ≤ A :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg (p i)) (Real.sqrt_nonneg (q i))
  have hA1 : A ≤ 1 := by
    have hn : 0 ≤ ∑ i, (a i - b i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hSingle] at hn
    linarith only [hn]
  have hPower (n : ℕ) : 1 - A ^ n ≤ (n : ℝ) * (1 - A) := by
    induction n with
    | zero => simp
    | succ n ih =>
        calc
          _ = (1 - A ^ n) + (1 - A) * A ^ n := by rw [pow_succ]; ring
          _ ≤ (n : ℝ) * (1 - A) + (1 - A) * 1 :=
            add_le_add ih (mul_le_mul_of_nonneg_left (pow_le_one₀ hA0 hA1)
              (sub_nonneg.mpr hA1))
          _ = _ := by rw [Nat.cast_succ]; ring
  have hProdSq (g : I → ℝ) :
      (∑ f : Fin K → I, (∏ j, g (f j)) ^ 2) = (∑ i, g i ^ 2) ^ K := by
    rw [Fintype.sum_pow]
    apply Finset.sum_congr rfl
    intro f _
    exact (Finset.prod_pow Finset.univ 2 (fun j : Fin K => g (f j))).symm
  have hProdA := hProdSq a
  have hProdB := hProdSq b
  rw [show (∑ i, a i ^ 2) = 1 by simp only [ha, hPMass], one_pow] at hProdA
  rw [show (∑ i, b i ^ 2) = 1 by simp only [hb, hQMass], one_pow] at hProdB
  have hCross : (∑ f : Fin K → I, (∏ j, a (f j)) * ∏ j, b (f j)) = A ^ K := by
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.sum_pow (fun i => a i * b i) K).symm
  change (∑ f : Fin K → I, ((∏ j, a (f j)) - ∏ j, b (f j)) ^ 2) ≤ _
  calc
    _ = 2 * (1 - A ^ K) := by
      simp_rw [hSplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hProdA, hProdB, hCross]
      ring
    _ ≤ 2 * ((K : ℝ) * (1 - A)) := mul_le_mul_of_nonneg_left (hPower K) (by norm_num)
    _ = (K : ℝ) * (2 * (1 - A)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hSingleBound (Nat.cast_nonneg _)

/-- One-sided relative bounds before interval normalization yield
the two-sided ratio needed for coherent product preparation. The
reference and approximate masses each use their own root mass. -/
public theorem normalized_bin_product_amplitude_error_le
    {I : Type*} [Fintype I] (mass estimate : I → ℝ) (tau : ℝ) (K : ℕ)
    (htau : 0 ≤ tau) (hMass : ∀ i, 0 ≤ mass i) (hRoot : 0 < ∑ i, mass i)
    (hLower : ∀ i, mass i ≤ estimate i)
    (hUpper : ∀ i, estimate i ≤ (1 + tau) * mass i) :
    (∑ f : Fin K → I,
      ((∏ j, Real.sqrt (mass (f j) / ∑ i, mass i)) -
        ∏ j, Real.sqrt (estimate (f j) / ∑ i, estimate i)) ^ 2) ≤ (K : ℝ) * tau ^ 2 := by
  let M := ∑ i, mass i
  let N := ∑ i, estimate i
  have hM : 0 < M := hRoot
  have hMN : M ≤ N := Finset.sum_le_sum fun i _ => hLower i
  have hN : 0 < N := hM.trans_le hMN
  have hNM : N ≤ (1 + tau) * M := by
    change (∑ i, estimate i) ≤ (1 + tau) * ∑ i, mass i
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hUpper i
  have hFactor : 0 < 1 + tau := by linarith only [htau]
  have hEstNonneg (i : I) : 0 ≤ estimate i := (hMass i).trans (hLower i)
  have hP : (∑ i, mass i / M) = 1 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hM.ne'
  have hQ : (∑ i, estimate i / N) = 1 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hN.ne'
  have hDiv : N / (1 + tau) ≤ M := by
    apply (div_le_iff₀ hFactor).mpr
    simpa only [mul_comm M (1 + tau)] using hNM
  apply relative_mass_product_amplitude_error_le (fun i => mass i / M)
    (fun i => estimate i / N) tau K htau
    (fun i => div_nonneg (hMass i) hM.le) (fun i => div_nonneg (hEstNonneg i) hN.le) hP hQ
  · intro i
    calc
      mass i / M ≤ estimate i / M := div_le_div_of_nonneg_right (hLower i) hM.le
      _ ≤ estimate i / (N / (1 + tau)) :=
        div_le_div_of_nonneg_left (hEstNonneg i) (div_pos hN hFactor) hDiv
      _ = (1 + tau) * (estimate i / N) := by rw [div_div_eq_mul_div]; ring
  · intro i
    calc
      estimate i / N ≤ estimate i / M := div_le_div_of_nonneg_left (hEstNonneg i) hM hMN
      _ ≤ ((1 + tau) * mass i) / M := div_le_div_of_nonneg_right (hUpper i) hM.le
      _ = (1 + tau) * (mass i / M) := mul_div_assoc _ _ _

end Qatlib.Concepts.FiniteProb.GaussianBounds
