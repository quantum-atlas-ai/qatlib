/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Probability.Chains.MarkovChains.FlatSpectrum.EuclideanBounds
public import Mathlib.LinearAlgebra.Eigenspace.Matrix

@[expose] public section

/-!
# Endpoint eigenvectors and detailed balance

For a finite row-stochastic kernel, eigenvectors at either endpoint of the flat
discriminant spectrum satisfy an edgewise square-root balance identity. Along
positive transition paths this forces full support for a nonzero endpoint vector
and gives a reversible probability by squaring and normalizing its coordinates.
The negative endpoint additionally requires every positive transition to switch
colors in a two-coloring. The positive endpoint gives the reversibility criterion
of [ClaudonPiquemalMonmarche2025], SI Proposition 10, with irreducibility expressed
by positive transition paths.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped BigOperators
open Qatlib.Foundations.MarkovChains.ReverseKernel (flat curved Stationary)

namespace Qatlib.Foundations.MarkovChains.FlatSpectrum

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A probability vector witnessing reversibility has full support and balances every edge. -/
def ReversibleProbability (P : Matrix I I ℝ) (π : I → ℝ) : Prop :=
  (∀ x, 0 < π x) ∧ (∑ x, π x) = 1 ∧ ∀ x y, π x * P x y = π y * P y x

/-- A probability satisfying detailed balance is stationary for the stochastic kernel. -/
theorem ReversibleProbability.stationary {P : Matrix I I ℝ} {π : I → ℝ}
    (hπ : ReversibleProbability P π) (hP : P ∈ rowStochastic ℝ I) :
    Stationary P π := by
  funext y
  change (∑ x, π x * P x y) = π y
  simp_rw [hπ.2.2 _ y, ← Finset.mul_sum, sum_row_of_mem_rowStochastic hP, mul_one]

/-- A real spectral value is witnessed by a nonzero vector for matrix multiplication. -/
private theorem mem_spectrum_iff_mulVec (A : Matrix I I ℝ) (μ : ℝ) :
    μ ∈ spectrum ℝ A ↔ ∃ v : I → ℝ, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, hv.apply_eq_smul⟩
  · rintro ⟨v, hv, h⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (x := v) ⟨Module.End.mem_eigenspace_iff.mpr h, hv⟩

/-- For either sign, the endpoint eigenvector equation is equivalent to edgewise balance. -/
theorem flat_endpoint_mulVec_iff (P : Matrix I I ℝ) (hP : P ∈ rowStochastic ℝ I)
    (v : I → ℝ) (ε : ℝ) (hε : ε ^ 2 = 1) :
    flat P *ᵥ v = ε • v ↔
      ∀ x y, Real.sqrt (P x y) * v x = ε * (Real.sqrt (P y x) * v y) := by
  have entry (x y : I) : flat P x y = Real.sqrt (P x y) * Real.sqrt (P y x) :=
    Real.sqrt_mul (hP.1 x y) _
  constructor
  · intro hev
    have zeroSum : ∑ x, ∑ y,
        (Real.sqrt (P x y) * v x - ε * (Real.sqrt (P y x) * v y)) ^ 2 = 0 := by
      have cross : (∑ x, ∑ y, v x * (flat P x y * v y)) = ∑ x, ε * (v x ^ 2) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.mul_sum]
        change v x * (flat P *ᵥ v) x = _
        rw [hev]
        change v x * (ε * v x) = _
        ring
      have row : ∀ x : I, (∑ y, P x y * v x ^ 2) = v x ^ 2 := fun x => by
        rw [← Finset.sum_mul, sum_row_of_mem_rowStochastic hP, one_mul]
      have expand (x y : I) :
          (Real.sqrt (P x y) * v x - ε * (Real.sqrt (P y x) * v y)) ^ 2 =
            P x y * v x ^ 2 + P y x * v y ^ 2 - (2 * ε) * (v x * (flat P x y * v y)) := by
        rw [entry]
        linear_combination
          (v x ^ 2) * Real.sq_sqrt (hP.1 x y) +
          (ε ^ 2 * v y ^ 2) * Real.sq_sqrt (hP.1 y x) +
          (P y x * v y ^ 2) * hε
      have col : (∑ x, ∑ y, P y x * v y ^ 2) = ∑ y, v y ^ 2 := by
        rw [Finset.sum_comm]
        simp_rw [row]
      simp_rw [expand, Finset.sum_sub_distrib, Finset.sum_add_distrib, row, col]
      rw [show (∑ x, ∑ y, (2 * ε) * (v x * (flat P x y * v y))) =
          (2 * ε) * ∑ x, ∑ y, v x * (flat P x y * v y) by simp_rw [Finset.mul_sum],
        cross, ← Finset.mul_sum]
      calc
        _ = (2 - (2 * ε) * ε) * ∑ x, v x ^ 2 := by ring
        _ = 0 := by rw [show 2 - (2 * ε) * ε = 0 by nlinarith only [hε], zero_mul]
    intro x y
    have hx := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp zeroSum x (Finset.mem_univ x)
    have hxy := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
      hx y (Finset.mem_univ y)
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hxy)
  · intro h
    funext x
    change (∑ y, flat P x y * v y) = ε * v x
    have eterm (y : I) : flat P x y * v y = P x y * (ε * v x) := by
      rw [entry]
      linear_combination -Real.sqrt (P x y) * ε * h x y +
        -(Real.sqrt (P x y) * Real.sqrt (P y x) * v y) * hε +
        (ε * v x) * Real.sq_sqrt (hP.1 x y)
    simp_rw [eterm, ← Finset.sum_mul, sum_row_of_mem_rowStochastic hP, one_mul]

omit [DecidableEq I] in
/-- A nonzero endpoint vector for a kernel with positive paths between all states has full support. -/
private theorem endpoint_ne_zero (P : Matrix I I ℝ)
    (hconn : ∀ x y, Relation.ReflTransGen (fun a b => 0 < P a b) x y)
    {v : I → ℝ} (hv : v ≠ 0) {ε : ℝ}
    (h : ∀ x y, Real.sqrt (P x y) * v x = ε * (Real.sqrt (P y x) * v y)) :
    ∀ x, v x ≠ 0 := by
  have hex : ∃ x, v x ≠ 0 := by
    by_contra! hall
    exact hv (funext hall)
  obtain ⟨start, hs⟩ := hex
  intro x
  induction hconn start x with
  | refl => exact hs
  | @tail a b _ hab ha =>
    intro hb
    have hz : Real.sqrt (P a b) * v a = 0 := by simp [h a b, hb]
    exact (mul_ne_zero (Real.sqrt_pos.mpr hab).ne' ha) hz

/-- Squaring and normalizing an endpoint vector with full support gives a reversible probability. -/
private theorem reversibleProbability_of_endpoint (P : Matrix I I ℝ)
    (hP : P ∈ rowStochastic ℝ I) [Nonempty I]
    {v : I → ℝ} (hv : ∀ x, v x ≠ 0) {ε : ℝ} (hε : ε ^ 2 = 1)
    (h : ∀ x y, Real.sqrt (P x y) * v x = ε * (Real.sqrt (P y x) * v y)) :
    ∃ π : I → ℝ, ReversibleProbability P π := by
  let total : ℝ := ∑ x, v x ^ 2
  have ht : 0 < total := Finset.sum_pos (fun x _ => sq_pos_of_ne_zero (hv x))
    Finset.univ_nonempty
  refine ⟨fun x => v x ^ 2 / total, fun x => div_pos (sq_pos_of_ne_zero (hv x)) ht, ?_, ?_⟩
  · rw [← Finset.sum_div, div_self ht.ne']
  · intro x y
    have hh := congrArg (fun a : ℝ => a ^ 2) (h x y)
    simp only [mul_pow, hε, one_mul, Real.sq_sqrt (hP.1 _ _)] at hh
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm _ (P x y), hh, mul_comm]

omit [DecidableEq I] in
/-- Detailed balance makes the products of square-root weights and transition amplitudes symmetric. -/
private theorem sqrt_balance (P : Matrix I I ℝ) (π : I → ℝ) (h : ReversibleProbability P π)
    (x y : I) :
    Real.sqrt (P x y) * Real.sqrt (π x) = Real.sqrt (P y x) * Real.sqrt (π y) := by
  simpa only [Real.sqrt_mul (h.1 x).le, Real.sqrt_mul (h.1 y).le,
    mul_comm (Real.sqrt (π x)), mul_comm (Real.sqrt (π y))] using
      congrArg Real.sqrt (h.2.2 x y)

/-- On an irreducible finite kernel, the positive endpoint occurs exactly for a reversible kernel. -/
theorem one_mem_spectrum_flat_iff (P : Matrix I I ℝ) (hP : P ∈ rowStochastic ℝ I)
    (hconn : ∀ x y, Relation.ReflTransGen (fun a b => 0 < P a b) x y) [Nonempty I] :
    1 ∈ spectrum ℝ (flat P) ↔ ∃ π : I → ℝ, ReversibleProbability P π := by
  rw [mem_spectrum_iff_mulVec]
  constructor
  · rintro ⟨v, hv, hev⟩
    have hε : (1 : ℝ) ^ 2 = 1 := by norm_num
    have h := (flat_endpoint_mulVec_iff P hP v 1 hε).mp hev
    exact reversibleProbability_of_endpoint P hP (endpoint_ne_zero P hconn hv h) hε h
  · rintro ⟨π, hπ⟩
    refine ⟨fun x => Real.sqrt (π x), ?_, (flat_endpoint_mulVec_iff P hP _ 1 (by norm_num)).mpr ?_⟩
    · intro he
      let x : I := Classical.choice ‹Nonempty I›
      exact (Real.sqrt_pos.mpr (hπ.1 x)).ne' (congrFun he x)
    · intro x y
      simpa only [one_mul] using sqrt_balance P π hπ x y

/-- On an irreducible finite kernel, the negative endpoint requires reversibility and a two-coloring
that switches color at every positive transition. -/
theorem neg_one_mem_spectrum_flat_iff (P : Matrix I I ℝ) (hP : P ∈ rowStochastic ℝ I)
    (hconn : ∀ x y, Relation.ReflTransGen (fun a b => 0 < P a b) x y) [Nonempty I] :
    (-1 : ℝ) ∈ spectrum ℝ (flat P) ↔
      (∃ π : I → ℝ, ReversibleProbability P π) ∧
      ∃ color : I → Bool, ∀ x y, 0 < P x y → color x ≠ color y := by
  rw [mem_spectrum_iff_mulVec]
  have hε : (-1 : ℝ) ^ 2 = 1 := by norm_num
  constructor
  · rintro ⟨v, hv, hev⟩
    have h := (flat_endpoint_mulVec_iff P hP v (-1) hε).mp hev
    have hz := endpoint_ne_zero P hconn hv h
    refine ⟨reversibleProbability_of_endpoint P hP hz hε h,
      fun x => decide (0 < v x), ?_⟩
    intro x y hxy
    have ha := Real.sqrt_pos.mpr hxy
    have hb := Real.sqrt_nonneg (P y x)
    have hedge := h x y
    by_cases hx : 0 < v x
    · have hy : ¬ 0 < v y := by
        intro hy
        nlinarith only [hedge, mul_pos ha hx, mul_nonneg hb hy.le]
      simp [hx, hy]
    · have hy : 0 < v y := by
        by_contra! hy
        exact (mul_neg_of_pos_of_neg ha (lt_of_le_of_ne (le_of_not_gt hx) (hz x))).not_ge
          (by rw [hedge]; linarith [mul_nonpos_of_nonneg_of_nonpos hb hy])
      simp [hx, hy]
  · rintro ⟨⟨π, hπ⟩, color, hc⟩
    let v (x : I) := if color x then Real.sqrt (π x) else -Real.sqrt (π x)
    refine ⟨v, ?_, (flat_endpoint_mulVec_iff P hP v (-1) hε).mpr ?_⟩
    · intro he
      let x : I := Classical.choice ‹Nonempty I›
      have hx := congrFun he x
      change v x = 0 at hx
      unfold v at hx
      split at hx <;> linarith [Real.sqrt_pos.mpr (hπ.1 x)]
    · intro x y
      have hb := sqrt_balance P π hπ x y
      by_cases hxy : 0 < P x y
      · have hd := hc x y hxy
        cases hcx : color x <;> cases hcy : color y <;> simp_all [v]
      · have hz := le_antisymm (le_of_not_gt hxy) (hP.1 x y)
        have hzy : P y x = 0 := by
          have hbal := hπ.2.2 x y
          rw [hz, mul_zero] at hbal
          exact (mul_eq_zero.mp hbal.symm).resolve_left (hπ.1 y).ne'
        simp [hz, hzy]

omit [Fintype I] [DecidableEq I] in
/-- Full-support detailed balance makes the flat and curved discriminants coincide. -/
theorem flat_eq_curved_of_balance (P : Matrix I I ℝ) (π : I → ℝ)
    (hπ : ∀ x, 0 < π x) (hbal : ∀ x y, π x * P x y = π y * P y x) :
    flat P = curved P π := by
  ext x y
  change Real.sqrt (P x y * P y x) = Real.sqrt (P x y * (π x * P x y / π y))
  rw [hbal x y, mul_div_cancel_left₀ _ (hπ y).ne']

end Qatlib.Foundations.MarkovChains.FlatSpectrum
