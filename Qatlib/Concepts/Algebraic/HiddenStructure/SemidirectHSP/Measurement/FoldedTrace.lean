/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Algebraic.HiddenStructure.SemidirectHSP.Measurement.PgmSupport
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Folded trace and fiber success estimates

Computes the success trace for the diagonal fiber model and develops scalar
bounds on the sums that occur in it.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Matrix Complex

noncomputable section

namespace Qatlib.Concepts.SemidirectHSP.FoldedTrace

/-- Square sum upper bound sqrt multiplication. -/
theorem sq_sum_le_sqrt_mul {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (∑ i, p i) ^ 2 ≤ (∑ i, Real.sqrt (p i)) * ∑ i, p i * Real.sqrt (p i) := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := Finset.univ) (r := p)
    (f := fun i => Real.sqrt (p i)) (g := fun i => p i * Real.sqrt (p i))
    (fun i _ => Real.sqrt_nonneg _)
    (fun i _ => mul_nonneg (hp i) (Real.sqrt_nonneg _))
    (fun i _ => by
      show p i ^ 2 ≤ Real.sqrt (p i) * (p i * Real.sqrt (p i))
      rw [show Real.sqrt (p i) * (p i * Real.sqrt (p i)) = p i * Real.sqrt (p i) ^ 2 by ring,
        Real.sq_sqrt (hp i)]
      exact le_of_eq (by ring))
  simpa using h

/-- Sqrt multiplication square upper bound square. -/
theorem sqrt_mul_sq_le_sq {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (∑ i, p i * Real.sqrt (p i)) ^ 2 ≤ (∑ i, p i) * ∑ i, p i ^ 2 := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := Finset.univ)
    (r := fun i => p i * Real.sqrt (p i)) (f := p) (g := fun i => p i ^ 2)
    (fun i _ => hp i) (fun i _ => sq_nonneg _)
    (fun i _ => by
      show (p i * Real.sqrt (p i)) ^ 2 ≤ p i * p i ^ 2
      rw [mul_pow, Real.sq_sqrt (hp i)]
      exact le_of_eq (by ring))
  simpa using h

/-- Lse renyi. -/
theorem lse_renyi {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) :
    1 ≤ (∑ i, Real.sqrt (p i)) ^ 2 * ∑ i, p i ^ 2 := by
  have h1 := sq_sum_le_sqrt_mul p hp
  have h2 := sqrt_mul_sq_le_sq p hp
  have hA : 0 ≤ ∑ i, Real.sqrt (p i) :=
    Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _)
  have hB : 0 ≤ ∑ i, p i * Real.sqrt (p i) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (Real.sqrt_nonneg _))
  have hAB : (1 : ℝ) ≤ (∑ i, Real.sqrt (p i)) * ∑ i, p i * Real.sqrt (p i) := by
    have : (∑ i, p i) ^ 2 = 1 := by rw [hsum]; norm_num
    linarith [h1]
  have hB2 : (∑ i, p i * Real.sqrt (p i)) ^ 2 ≤ ∑ i, p i ^ 2 := by
    simpa [hsum] using h2
  have hAB0 : (0 : ℝ) ≤ (∑ i, Real.sqrt (p i)) * ∑ i, p i * Real.sqrt (p i) :=
    le_trans zero_le_one hAB
  have hsq : (1 : ℝ) ≤ ((∑ i, Real.sqrt (p i)) * ∑ i, p i * Real.sqrt (p i)) ^ 2 := by
    nlinarith [hAB, hAB0, sq_nonneg ((∑ i, Real.sqrt (p i)) * ∑ i, p i * Real.sqrt (p i) - 1)]
  calc (1 : ℝ) ≤ ((∑ i, Real.sqrt (p i)) * ∑ i, p i * Real.sqrt (p i)) ^ 2 := hsq
    _ = (∑ i, Real.sqrt (p i)) ^ 2 * (∑ i, p i * Real.sqrt (p i)) ^ 2 := by ring
    _ ≤ (∑ i, Real.sqrt (p i)) ^ 2 * ∑ i, p i ^ 2 :=
      mul_le_mul_of_nonneg_left hB2 (sq_nonneg _)

/-- Lse renyi. -/
theorem lse_renyi' {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (hcoll : 0 < ∑ i, p i ^ 2) :
    (∑ i, Real.sqrt (p i)) ^ 2 ≥ ((∑ i, p i ^ 2))⁻¹ := by
  have h := lse_renyi p hp hsum
  rw [ge_iff_le, inv_eq_one_div, div_le_iff₀ hcoll]
  linarith [h]

/-- Harm mean lower bound. -/
theorem harm_mean_ge {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ((Fintype.card ι : ℝ))⁻¹ * ∑ i, (f i)⁻¹
      ≥ 1 / (((Fintype.card ι : ℝ))⁻¹ * ∑ i, f i) := by
  have hn : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty ι›
  have hS : 0 < ∑ i, f i :=
    Finset.sum_pos (fun i _ => hf i) Finset.univ_nonempty
  -- The reciprocal-sum inequality gives`n² / S ≤ Σ 1/f`
  have hmain : (Fintype.card ι : ℝ) ^ 2 / (∑ i, f i) ≤ ∑ i, (f i)⁻¹ := by
    have h := Finset.sq_sum_div_le_sum_sq_div (Finset.univ) (fun _ : ι => (1 : ℝ))
      (g := fun i => f i) (fun i _ => hf i)
    simpa [Finset.sum_const, Nat.cast_ofNat] using h

  have h2 : (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ)
      ≤ (∑ i, (f i)⁻¹) * ∑ i, f i := by
    have h := (div_le_iff₀ hS).1 hmain
    linarith [h]
  -- `1 / (n⁻¹ S) = n / S`
  have hkey : 1 / (((Fintype.card ι : ℝ))⁻¹ * ∑ i, f i)
      = (Fintype.card ι : ℝ) / ∑ i, f i := by
    field_simp
  rw [hkey, ge_iff_le, div_le_iff₀ hS]
  have heq : ((Fintype.card ι : ℝ))⁻¹ * (∑ i, (f i)⁻¹) * (∑ i, f i)
      = ((∑ i, (f i)⁻¹) * ∑ i, f i) / (Fintype.card ι : ℝ) := by
    rw [div_eq_inv_mul]
    ring
  rw [heq, le_div_iff₀ hn]
  linarith [h2]

section FoldedTrace

variable {X W ι : Type*} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [DecidableEq W] in
/-- Trace fiber. -/
theorem trace_fiber {a b : X × W → X × W → ℂ}
    {A B : Matrix (X × W) (X × W) ℂ}
    (hA : ∀ i j, A i j = if i.1 = j.1 then a i j else 0)
    (hB : ∀ i j, B i j = if i.1 = j.1 then b i j else 0) :
    (A * B).trace = ∑ x : X, ∑ w : W, ∑ v : W, a (x, w) (x, v) * b (x, v) (x, w) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have h1 : ∀ i j : X × W, A i j * B j i = if i.1 = j.1 then a i j * b j i else 0 := by
    intro i j
    rw [hA i j, hB j i]
    by_cases h : i.1 = j.1
    · rw [ite_eq_left h, ite_eq_left h.symm, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), ite_eq_right h, zero_mul]
  simp only [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun w _ => ?_))
  rw [Finset.sum_eq_single x]
  · simp
  · intro x' _ hx'
    simp [Ne.symm hx']
  · intro hx
    exact absurd (Finset.mem_univ x) hx

omit [DecidableEq ι] in
/-- Fold the successor index identity. -/
theorem foldSucc_eq (c : ℝ) (κ : ι → W → W → ℂ) (η : X → W → ℝ)
    (hc : 0 < c) (hη : ∀ x w, 0 < η x w)
    (hκ : ∀ w v, ∑ d, κ d w v = if w = v then ((Fintype.card ι : ℕ) : ℂ) else 0)
    (d : ι) (hκ1 : ∀ w v, κ d w v * κ d v w = 1) :
    (Qatlib.Concepts.SemidirectHSP.PgmSupport.pgmEffect (S := ∑ d, Qatlib.Concepts.SemidirectHSP.PgmSupport.foldState (ι := ι) c κ η d)
        (Qatlib.Concepts.SemidirectHSP.PgmSupport.foldRoot hc hη hκ) (Qatlib.Concepts.SemidirectHSP.PgmSupport.foldState (ι := ι) c κ η) d
      * Qatlib.Concepts.SemidirectHSP.PgmSupport.foldState (ι := ι) c κ η d).trace
      = ((c / Qatlib.Concepts.SemidirectHSP.PgmSupport.cardR (ι := ι) : ℝ) : ℂ) *
        ∑ x : X, ((∑ w : W, ((Real.sqrt (η x w) : ℝ) : ℂ)) ^ 2) := by

  have hA : ∀ i j : X × W,
      Qatlib.Concepts.SemidirectHSP.PgmSupport.pgmEffect (S := ∑ d, Qatlib.Concepts.SemidirectHSP.PgmSupport.foldState (ι := ι) c κ η d)
          (Qatlib.Concepts.SemidirectHSP.PgmSupport.foldRoot hc hη hκ) (Qatlib.Concepts.SemidirectHSP.PgmSupport.foldState (ι := ι) c κ η) d i j
        = if i.1 = j.1 then κ d i.2 j.2 * ((Qatlib.Concepts.SemidirectHSP.PgmSupport.cardR (ι := ι) : ℂ))⁻¹ else 0 :=
    fun i j => Qatlib.Concepts.SemidirectHSP.PgmSupport.foldEffect_apply hc hη hκ d i j
  have hB : ∀ i j : X × W,
      Qatlib.Concepts.SemidirectHSP.PgmSupport.foldState (ι := ι) c κ η d i j
        = if i.1 = j.1 then (c : ℂ) * κ d i.2 j.2 *
            ((Real.sqrt (η i.1 i.2 * η j.1 j.2) : ℝ) : ℂ) else 0 :=
    fun i j => rfl
  rw [trace_fiber hA hB]

  have hterm : ∀ (x : X) (w v : W),
      (κ d w v * ((Qatlib.Concepts.SemidirectHSP.PgmSupport.cardR (ι := ι) : ℂ))⁻¹) *
        ((c : ℂ) * κ d v w * ((Real.sqrt (η x v * η x w) : ℝ) : ℂ))
      = ((c / Qatlib.Concepts.SemidirectHSP.PgmSupport.cardR (ι := ι) : ℝ) : ℂ) *
        ((Real.sqrt (η x w) * Real.sqrt (η x v) : ℝ) : ℂ) := by
    intro x w v
    have hs : Real.sqrt (η x v * η x w) = Real.sqrt (η x w * η x v) := by rw [mul_comm]
    rw [hs]
    exact Qatlib.Concepts.SemidirectHSP.PgmSupport.foldTerm_eq (ι := ι) (c := c) (κ := κ) (η := η) hc hη d hκ1 x w v
  simp only [hterm]

  simp only [← Finset.mul_sum]
  congr 1
  -- 4) `Σ_w Σ_v √η_w √η_v = (Σ_w √η_w)²`
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [pow_two, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun v _ => ?_))
  push_cast
  ring

end FoldedTrace

section Synthesis

/-- Assembly. -/
theorem assembly {Q Xc U C P S : ℝ} (hQ : 0 < Q) (hX : 0 < Xc) (hU : 0 < U) (hC : 0 < C)
    (hCU : C = U) (hcard : Q ≤ Xc ^ 2)
    (hA : Q⁻¹ * S ≤ P) (hJ : 1 / (Xc⁻¹ * C) ≤ Xc⁻¹ * S) :
    1 / U ≤ P := by

  have h1 : Xc ^ 2 / C ≤ S := by
    have hm := mul_le_mul_of_nonneg_left hJ (le_of_lt hX)
    have e1 : Xc * (Xc⁻¹ * S) = S := by field_simp
    have e2 : Xc * (1 / (Xc⁻¹ * C)) = Xc ^ 2 / C := by
      field_simp
    rw [e2, e1] at hm
    exact hm

  have h2 : Xc ^ 2 / (Q * C) ≤ Q⁻¹ * S := by
    have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt (inv_pos.mpr hQ))
    calc Xc ^ 2 / (Q * C) = Q⁻¹ * (Xc ^ 2 / C) := by
          field_simp
      _ ≤ Q⁻¹ * S := hm

  have h3 : 1 / C ≤ Xc ^ 2 / (Q * C) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hcard, hQ, hC]
  calc 1 / U = 1 / C := by rw [hCU]
    _ ≤ Xc ^ 2 / (Q * C) := h3
    _ ≤ Q⁻¹ * S := h2
    _ ≤ P := hA

/-- Fold success lower bound of collision bound. -/
theorem fold_success_ge_of_collision_bound {X ι : Type*} [Fintype X] [Fintype ι] [Nonempty ι] [Nonempty X]
    (p : X → ι → ℝ) (hp : ∀ x s, 0 ≤ p x s) (hnorm : ∀ x, ∑ s, p x s = 1)
    (ρ : ι → ℝ) (k : ℕ) (P : ℝ)
    (hP : P = ((Fintype.card ι : ℝ))⁻¹ * ∑ x, (∑ s, Real.sqrt (p x s)) ^ 2)
    (hcoll : ∑ u, ρ u ^ k = ∑ x, ∑ s, p x s ^ 2)
    (hcard : (Fintype.card ι : ℝ) ≤ ((Fintype.card X : ℝ)) ^ 2)
    (hpos : 0 < ∑ u, ρ u ^ k) :
    P ≥ 1 / ∑ u, ρ u ^ k := by
  set coll : X → ℝ := fun x => ∑ s, p x s ^ 2 with hcolldef

  have hcollpos : ∀ x, 0 < coll x := by
    intro x
    have hex : ∃ s, 0 < p x s := by
      by_contra h
      have hle : ∀ s, p x s ≤ 0 := fun s => le_of_not_gt (fun hs => h ⟨s, hs⟩)
      have hz : ∀ s, p x s = 0 := fun s => le_antisymm (hle s) (hp x s)
      have h1 := hnorm x
      simp [hz] at h1
    obtain ⟨s, hs⟩ := hex
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨s, Finset.mem_univ _, pow_pos hs 2⟩

  have hA : ((Fintype.card ι : ℝ))⁻¹ * ∑ x, (1 : ℝ) / coll x ≤ P := by
    rw [hP]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.sum_le_sum (fun x _ => ?_)
    have h := lse_renyi' (p := p x) (fun s => hp x s) (hnorm x) (hcollpos x)
    simpa [coll, one_div] using h
  -- Apply Jensen's inequality.
  have hJ : 1 / (((Fintype.card X : ℝ))⁻¹ * ∑ x, coll x)
      ≤ ((Fintype.card X : ℝ))⁻¹ * ∑ x, (1 : ℝ) / coll x :=
    by simpa [one_div] using harm_mean_ge coll hcollpos

  have hCU : ∑ x, coll x = ∑ u, ρ u ^ k := by
    rw [hcoll]
  have hQ : (0 : ℝ) < (Fintype.card ι : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ‹Nonempty ι›)
  have hX : (0 : ℝ) < (Fintype.card X : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ‹Nonempty X›)
  have hC : 0 < ∑ x, coll x := Finset.sum_pos (fun x _ => hcollpos x) Finset.univ_nonempty
  have hmain := assembly hQ hX hpos hC hCU hcard hA hJ
  exact hmain

/-- Fold success lower bound of collision bound of positive. -/
theorem fold_success_ge_of_collision_bound_of_positive {X ι : Type*} [Fintype X] [Fintype ι] [Nonempty ι] [Nonempty X]
    (p : X → ι → ℝ) (hp : ∀ x s, 0 ≤ p x s) (hnorm : ∀ x, ∑ s, p x s = 1)
    (ρ : ι → ℝ) (k : ℕ) (P : ℝ)
    (hP : P = ((Fintype.card ι : ℝ))⁻¹ * ∑ x, (∑ s, Real.sqrt (p x s)) ^ 2)
    (hcoll : ((Fintype.card ι : ℝ))⁻¹ * ∑ u, ρ u ^ k
             = ((Fintype.card ι : ℝ))⁻¹ * ∑ x, ∑ s, p x s ^ 2)
    (hcard : (Fintype.card ι : ℝ) ≤ ((Fintype.card X : ℝ)) ^ 2)
    (hpos : 0 < ∑ u, ρ u ^ k) :
    P ≥ 1 / ∑ u, ρ u ^ k := by
  have hQne : ((Fintype.card ι : ℝ))⁻¹ ≠ 0 :=
    inv_ne_zero (ne_of_gt (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ‹Nonempty ι›)))
  exact fold_success_ge_of_collision_bound p hp hnorm ρ k P hP (mul_left_cancel₀ hQne hcoll) hcard hpos

end Synthesis

end Qatlib.Concepts.SemidirectHSP.FoldedTrace
