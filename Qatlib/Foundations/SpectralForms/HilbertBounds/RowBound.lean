/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Finiteness
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# Weighted row sums of the Hilbert matrix

The row sums with half-integer inverse-square-root weights satisfy the sharp upper bound
used in [HoyerNeerbekShi2001], Lemma 6. Integrating the kernel
`1 / ((a + u) * √u)` bounds each finite sum by `π / √a`.
-/

set_option maxHeartbeats 1600000

noncomputable section

open scoped BigOperators
open Finset MeasureTheory

namespace Qatlib.Foundations.SpectralForms.HilbertBounds

/-- The Hilbert kernel `u ↦ 1/((a+u)√u)`. -/
def hilbertKernel (a u : ℝ) : ℝ := 1 / ((a + u) * Real.sqrt u)

/-- An antiderivative `(2/√a)·arctan(√u/√a)` of the Hilbert kernel. -/
def hilbertPrimitive (a u : ℝ) : ℝ := (2 / Real.sqrt a) * Real.arctan (Real.sqrt u / Real.sqrt a)

/-- Rewrite the Hilbert kernel using the negative power `u^(-1/2)`. -/
lemma kernel_eq_of_pos {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    hilbertKernel a u = (1 / a) * (u ^ (-(1/2) : ℝ) - Real.sqrt u / (a + u)) := by
  have hsqrt : (0:ℝ) < Real.sqrt u := Real.sqrt_pos.2 hu
  have hpow : u ^ (-(1/2) : ℝ) = 1 / Real.sqrt u := by
    rw [Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow]
    simp
  unfold hilbertKernel
  rw [hpow]
  field_simp
  rw [Real.sq_sqrt hu.le]
  ring

/-- The antiderivative `hilbertPrimitive a` has derivative `hilbertKernel a` at every `u > 0`. -/
lemma hasDerivAt_primitive {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    HasDerivAt (fun u => hilbertPrimitive a u) (hilbertKernel a u) u := by
  have hsa : (0:ℝ) < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsu : (0:ℝ) < Real.sqrt u := Real.sqrt_pos.2 hu
  unfold hilbertPrimitive hilbertKernel
  have hsqrt : HasDerivAt (fun u : ℝ => Real.sqrt u) (1 / (2 * Real.sqrt u)) u :=
    Real.hasDerivAt_sqrt hu.ne'
  have hdiv : HasDerivAt (fun u : ℝ => Real.sqrt u / Real.sqrt a)
      ((1 / (2 * Real.sqrt u)) / Real.sqrt a) u :=
    hsqrt.div_const _
  have harctan := hdiv.arctan
  have hmain := harctan.const_mul (2 / Real.sqrt a)
  have heq : (2 / Real.sqrt a) *
      (1 / (1 + (Real.sqrt u / Real.sqrt a) ^ 2) * ((1 / (2 * Real.sqrt u)) / Real.sqrt a))
      = 1 / ((a + u) * Real.sqrt u) := by
    rw [div_pow, Real.sq_sqrt hu.le, Real.sq_sqrt ha.le]
    field_simp
    nlinarith [Real.sq_sqrt ha.le, Real.sq_sqrt hu.le]
  rw [heq] at hmain
  exact hmain

/-- The Hilbert kernel is interval integrable on `[0, B]` for `B ≥ 0`. -/
lemma intervalIntegrable_kernel {a : ℝ} (ha : 0 < a) {B : ℝ} (hB : 0 ≤ B) :
    IntervalIntegrable (fun u => hilbertKernel a u) volume 0 B := by
  have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-(1/2) : ℝ)) volume 0 B :=
    intervalIntegral.intervalIntegrable_rpow' (a := (0:ℝ)) (b := B)
      (by norm_num : (-1:ℝ) < -(1/2))
  have h2 : IntervalIntegrable (fun u : ℝ => Real.sqrt u / (a + u)) volume 0 B := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div
    · exact Real.continuous_sqrt.continuousOn
    · exact (continuous_const.add continuous_id).continuousOn
    · intro x hx
      rw [Set.uIcc_of_le hB] at hx
      exact (by linarith [hx.1] : a + x ≠ 0)
  have h3 : IntervalIntegrable
      (fun u : ℝ => (1/a) * (u ^ (-(1/2):ℝ) - Real.sqrt u / (a+u))) volume 0 B :=
    (h1.sub h2).const_mul (1/a)
  refine h3.congr ?_
  intro x hx
  rw [Set.uIoc_of_le hB] at hx
  exact (kernel_eq_of_pos ha hx.1).symm

/-- Fundamental theorem of calculus for the Hilbert kernel on `[x, y]` with `0 ≤ x`. -/
lemma integral_kernel_of_nonneg {a x y : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ∫ u in x..y, hilbertKernel a u = hilbertPrimitive a y - hilbertPrimitive a x := by
  have hcont : ContinuousOn (fun u => hilbertPrimitive a u) (Set.Icc x y) := by
    unfold hilbertPrimitive
    fun_prop
  have hderiv : ∀ u ∈ Set.Ioo x y, HasDerivAt (fun u => hilbertPrimitive a u) (hilbertKernel a u) u := by
    intro u hu
    exact hasDerivAt_primitive ha (by linarith [hx, hu.1])
  have hint : IntervalIntegrable (fun u => hilbertKernel a u) volume x y := by
    exact (intervalIntegrable_kernel ha hx).symm.trans
      (intervalIntegrable_kernel ha (le_trans hx hxy))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy hcont hderiv hint

/-- The integral of the Hilbert kernel over `[0, m]` equals `hilbertPrimitive a m`. -/
lemma integral_kernel {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ∫ u in (0:ℝ)..(m:ℝ), hilbertKernel a u = hilbertPrimitive a (m:ℝ) := by
  rw [integral_kernel_of_nonneg ha (le_refl 0) (Nat.cast_nonneg m)]
  simp [hilbertPrimitive, Real.arctan_zero]

/-- The integral of the Hilbert kernel over `[0, m]` is at most `π/√a`. -/
lemma integral_kernel_le {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ∫ u in (0:ℝ)..(m:ℝ), hilbertKernel a u ≤ Real.pi / Real.sqrt a := by
  rw [integral_kernel ha m]
  have hsa : (0:ℝ) < Real.sqrt a := Real.sqrt_pos.2 ha
  have hlt : Real.arctan (Real.sqrt (m:ℝ) / Real.sqrt a) < Real.pi / 2 :=
    Real.arctan_lt_pi_div_two _
  have hstep : hilbertPrimitive a (m:ℝ) ≤ (2 / Real.sqrt a) * (Real.pi / 2) := by
    unfold hilbertPrimitive
    exact mul_le_mul_of_nonneg_left hlt.le (by positivity)
  have heq : (2 / Real.sqrt a) * (Real.pi / 2) = Real.pi / Real.sqrt a := by
    field_simp
  linarith

/-- For `z ≥ 0`, `sin(arctan z) = z/√(1+z²) ≤ arctan z`. -/
lemma arctan_ge_sin {z : ℝ} (hz : 0 ≤ z) :
    z / Real.sqrt (1 + z^2) ≤ Real.arctan z := by
  rw [← Real.sin_arctan z]
  rcases eq_or_lt_of_le hz with h | h
  · rw [← h]; simp
  · exact (Real.sin_lt (Real.arctan_pos.2 h)).le

/-- If `0 ≤ q ≤ p` then `arctan p - arctan q ≥ (p-q)/√((1+p²)(1+q²))`. -/
lemma arctan_sub_ge {p q : ℝ} (hq0 : 0 ≤ q) (hpq : q ≤ p) :
    (p - q) / Real.sqrt ((1 + p^2) * (1 + q^2)) ≤ Real.arctan p - Real.arctan q := by
  have hp0 : 0 ≤ p := le_trans hq0 hpq
  have hmono : Real.arctan q ≤ Real.arctan p := Real.arctan_mono hpq
  have hα : 0 ≤ Real.arctan p - Real.arctan q := by linarith
  have hsp : Real.sqrt (1 + p^2) ≠ 0 := by positivity
  have hsq : Real.sqrt (1 + q^2) ≠ 0 := by positivity
  have hsin : Real.sin (Real.arctan p - Real.arctan q)
      = (p - q) / Real.sqrt ((1 + p^2) * (1 + q^2)) := by
    rw [Real.sin_sub, Real.sin_arctan, Real.cos_arctan, Real.sin_arctan, Real.cos_arctan,
      Real.sqrt_mul (by positivity : (0:ℝ) ≤ 1 + p^2) (1 + q^2)]
    field_simp
  rw [← hsin]
  rcases eq_or_lt_of_le hα with h | h
  · rw [← h]; simp
  · exact (Real.sin_lt h).le

/-- The key slackness identity: `8c(c-√(c²-1/4)) = 2c/(c+√(c²-1/4)) ≥ 1`. -/
lemma slab_slack {c : ℝ} (hc : 1/2 ≤ c) :
    1 ≤ 8 * c * (c - Real.sqrt (c^2 - 1/4)) := by
  set s : ℝ := Real.sqrt (c^2 - 1/4) with hs
  have hcpos : 0 < c := by linarith
  have hs2 : s^2 = c^2 - 1/4 := Real.sq_sqrt (by nlinarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsc : s ≤ c := by nlinarith
  have hden : 0 < c + s := by linarith
  have hkey : 8 * c * (c - s) = 2 * c / (c + s) := by
    field_simp [hden.ne']
    nlinarith [hs2]
  rw [hkey]
  rw [le_div_iff₀ hden]
  linarith

/-- The exact slab inequality for the Hilbert kernel with width `1/2`. -/
lemma kernel_slab {a c : ℝ} (ha : 0 < a) (hc : 1/2 ≤ c) :
    hilbertKernel a c ≤ ∫ u in (c - 1/2)..(c + 1/2), hilbertKernel a u := by
  have hcpos : 0 < c := by linarith
  have hx0 : 0 ≤ c - 1/2 := by linarith
  have hxy : c - 1/2 ≤ c + 1/2 := by linarith
  rw [integral_kernel_of_nonneg ha hx0 hxy]
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  set p : ℝ := Real.sqrt (c + 1/2) / Real.sqrt a with hp
  set q : ℝ := Real.sqrt (c - 1/2) / Real.sqrt a with hq
  set D : ℝ := Real.sqrt (c + 1/2) - Real.sqrt (c - 1/2) with hD
  set S : ℝ := Real.sqrt ((a + c)^2 - 1/4) with hS
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hpq : q ≤ p := by
    rw [hp, hq]
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hsa.le
  have hD0 : 0 ≤ D := by rw [hD]; linarith [Real.sqrt_le_sqrt (by linarith : c - 1/2 ≤ c + 1/2)]
  have hSpos : 0 < S := by
    rw [hS]
    apply Real.sqrt_pos.2
    nlinarith
  have hp2 : p^2 = (c + 1/2) / a := by
    rw [hp]
    rw [div_pow, Real.sq_sqrt (by linarith : (0:ℝ) ≤ c + 1/2), Real.sq_sqrt ha.le]
  have hq2 : q^2 = (c - 1/2) / a := by
    rw [hq]
    rw [div_pow, Real.sq_sqrt (by linarith : (0:ℝ) ≤ c - 1/2), Real.sq_sqrt ha.le]
  have hprod : (1 + p^2) * (1 + q^2) = ((a + c)^2 - 1/4) / a^2 := by
    rw [hp2, hq2]
    field_simp
    ring
  have hsqrtprod : Real.sqrt ((1 + p^2) * (1 + q^2)) = S / a := by
    rw [hprod]
    rw [Real.sqrt_div (by nlinarith : (0:ℝ) ≤ (a + c)^2 - 1/4) (a^2)]
    rw [hS, Real.sqrt_sq ha.le]
  have hpdiff : p - q = D / Real.sqrt a := by
    rw [hp, hq, hD, sub_div]
  have hidentity : (2 / Real.sqrt a) * ((p - q) / Real.sqrt ((1 + p^2) * (1 + q^2)))
      = 2 * D / S := by
    rw [hpdiff, hsqrtprod]
    field_simp
    nlinarith [Real.sq_sqrt ha.le]
  have hcore : 1 / ((a + c) * Real.sqrt c) ≤ 2 * D / S := by
    have hA : 0 < a + c := by linarith
    have hcnn : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
    set s : ℝ := Real.sqrt (c^2 - 1/4) with hs
    have hs2 : s^2 = c^2 - 1/4 := Real.sq_sqrt (by nlinarith)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hsc : s ≤ c := by nlinarith
    have hD2 : D^2 = 2*c - 2*s := by
      rw [hD, hs]
      have h1 : Real.sqrt (c + 1/2) * Real.sqrt (c + 1/2) = c + 1/2 :=
        Real.mul_self_sqrt (by linarith)
      have h2 : Real.sqrt (c - 1/2) * Real.sqrt (c - 1/2) = c - 1/2 :=
        Real.mul_self_sqrt (by linarith)
      have h3 : Real.sqrt (c + 1/2) * Real.sqrt (c - 1/2) = Real.sqrt (c^2 - 1/4) := by
        rw [← Real.sqrt_mul (by linarith : (0:ℝ) ≤ c + 1/2)]
        congr 1
        ring
      nlinarith [h1, h2, h3, hs2]
    have hS2 : S^2 = (a + c)^2 - 1/4 := Real.sq_sqrt (by nlinarith)
    have hslack : 1 ≤ 8 * c * (c - s) := slab_slack hc
    have hsquare : S^2 ≤ (2 * D * (a + c) * Real.sqrt c)^2 := by
      rw [hS2, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hcpos)]
      rw [hD2]
      have hsA : (0:ℝ) ≤ (a + c)^2 := sq_nonneg _
      nlinarith [mul_nonneg hsA (by linarith : (0:ℝ) ≤ 8 * c * (c - s) - 1)]
    have hnonneg : 0 ≤ 2 * D * (a + c) * Real.sqrt c := by positivity
    have hSle : S ≤ 2 * D * (a + c) * Real.sqrt c := by
      rw [hS, ← Real.sqrt_sq hnonneg]
      apply Real.sqrt_le_sqrt
      rw [hS2] at hsquare
      exact hsquare
    rw [div_le_div_iff₀ (by positivity : (0:ℝ) < (a + c) * Real.sqrt c) hSpos]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hSle
  have hprim : hilbertPrimitive a (c + 1/2) - hilbertPrimitive a (c - 1/2)
      = (2 / Real.sqrt a) * (Real.arctan p - Real.arctan q) := by
    simp only [hilbertPrimitive, hp, hq]
    ring
  have hKform : hilbertKernel a c = 1 / ((a + c) * Real.sqrt c) := by rw [hilbertKernel]
  rw [hKform]
  calc 1 / ((a + c) * Real.sqrt c) ≤ 2 * D / S := hcore
    _ = (2 / Real.sqrt a) * ((p - q) / Real.sqrt ((1 + p^2) * (1 + q^2))) := hidentity.symm
    _ ≤ (2 / Real.sqrt a) * (Real.arctan p - Real.arctan q) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact arctan_sub_ge hq0 hpq
    _ = hilbertPrimitive a (c + 1/2) - hilbertPrimitive a (c - 1/2) := hprim.symm

/-- Sum of the slab inequalities against the integral. -/
lemma sum_kernel_slab {a : ℝ} (ha : 0 < a) (m : ℕ) :
    (∑ l ∈ range m, hilbertKernel a ((l:ℝ) + 1/2)) ≤ ∫ u in (0:ℝ)..(m:ℝ), hilbertKernel a u := by
  have hstep : ∀ l ∈ range m, hilbertKernel a ((l:ℝ) + 1/2) ≤ ∫ u in (l:ℝ)..((l:ℝ)+1), hilbertKernel a u := by
    intro l _
    have hl : (0:ℝ) ≤ (l:ℝ) := by exact_mod_cast Nat.zero_le l
    have h := kernel_slab ha (a := a) (c := (l:ℝ) + 1/2)
      (by linarith [hl] : (1/2:ℝ) ≤ (l:ℝ) + 1/2)
    have e1 : ((l:ℝ) + 1/2) - 1/2 = (l:ℝ) := by ring
    have e2 : ((l:ℝ) + 1/2) + 1/2 = (l:ℝ) + 1 := by ring
    rwa [e1, e2] at h
  have hsum := Finset.sum_le_sum hstep
  have hadj : (∑ l ∈ range m, ∫ u in (l:ℝ)..((l:ℝ)+1), hilbertKernel a u)
      = ∫ u in (0:ℝ)..(m:ℝ), hilbertKernel a u := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun u => hilbertKernel a u) (μ := volume) (a := fun l : ℕ => (l:ℝ)) (n := m) ?_
    · simpa using h
    · intro k hk
      exact (intervalIntegrable_kernel ha (Nat.cast_nonneg k)).symm.trans
        (intervalIntegrable_kernel ha (Nat.cast_nonneg (k+1)))
  linarith [hsum, hadj]

/-- Row sum bound for the Hilbert matrix: exact constant `π`. -/
theorem hilbert_row_sum_le {m k : ℕ} (hk : 1 ≤ k) :
    (∑ l ∈ range m, 1 / (((k:ℝ) + (l:ℝ)) * Real.sqrt ((l:ℝ)+1/2)))
      ≤ Real.pi / Real.sqrt ((k:ℝ) - 1/2) := by
  have hk1 : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have ha : 0 < (k:ℝ) - 1/2 := by linarith
  have h := le_trans (sum_kernel_slab ha m) (integral_kernel_le ha m)
  have hcongr : (∑ l ∈ range m, hilbertKernel ((k:ℝ) - 1/2) ((l:ℝ) + 1/2))
      = ∑ l ∈ range m, 1 / (((k:ℝ) + (l:ℝ)) * Real.sqrt ((l:ℝ)+1/2)) := by
    apply Finset.sum_congr rfl
    intro l _
    rw [hilbertKernel]
    congr 1
    ring
  rwa [hcongr] at h

end Qatlib.Foundations.SpectralForms.HilbertBounds
