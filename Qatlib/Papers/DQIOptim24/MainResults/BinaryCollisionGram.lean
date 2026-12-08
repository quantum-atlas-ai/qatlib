/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DQIOptim24.MainResults.Source.Definitions
import Mathlib.Tactic.Ring

/-!
# The binary DQI collision Gram matrix

In Lemma 10.1, amplitudes from different Hamming shells can reach the
same syndrome. Expanding the squared norm therefore keeps every pair of
errors whose syndromes coincide. This produces the exact finite-size
matrix of equation (145).

## References

* [DQIOptim24]
-/

@[expose] public section

open scoped BigOperators
open Qatlib.Papers.DQIOptim24.MainResults.Source

namespace Qatlib.Papers.DQIOptim24

variable {m n L : ℕ}

/-- The signed weight-`k` contributions arriving at the chosen syndrome. -/
noncomputable def shellSignSum (B : Matrix (Fin m) (Fin n) (ZMod 2))
    (v : Fin m → ZMod 2) (k : ℕ) (z : Fin n → ZMod 2) : ℝ :=
  ∑ y ∈ shell (ZMod 2) m k, sign2 (dot2 v y) * (if z = syndrome B y then 1 else 0)

/-- One normalized layer of the real binary DQI syndrome vector. -/
noncomputable def syndromeLayer (B : Matrix (Fin m) (Fin n) (ZMod 2))
    (v : Fin m → ZMod 2) (k : ℕ) (z : Fin n → ZMod 2) : ℝ :=
  (1 / Real.sqrt (m.choose k : ℝ)) * shellSignSum B v k z

private theorem sign_add (a b : ZMod 2) : sign2 a * sign2 b = sign2 (a + b) := by
  have ht : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have ho : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases ht a with ha | ha <;> rcases ht b with hb | hb <;>
    simp [ha, hb, sign2, ho, h11]

private theorem dot_add (v y y' : Fin m → ZMod 2) :
    dot2 v (y + y') = dot2 v y + dot2 v y' := by
  simp only [dot2, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem two_ket_sum {ι : Type} [Fintype ι] [DecidableEq ι] (s t : ι) :
    (∑ z : ι, (if z = s then (1 : ℝ) else 0) * (if z = t then 1 else 0)) =
      if s = t then 1 else 0 := by
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem shellSignSum_gram (B : Matrix (Fin m) (Fin n) (ZMod 2))
    (v : Fin m → ZMod 2) (k k' : ℕ) :
    (∑ z, shellSignSum B v k z * shellSignSum B v k' z) =
      ∑ y ∈ shell (ZMod 2) m k, ∑ y' ∈ shell (ZMod 2) m k',
        sign2 (dot2 v (y + y')) * (if syndrome B y = syndrome B y' then 1 else 0) := by
  have hexpand :
      (∑ z, shellSignSum B v k z * shellSignSum B v k' z) =
        ∑ z : Fin n → ZMod 2, ∑ y ∈ shell (ZMod 2) m k, ∑ y' ∈ shell (ZMod 2) m k',
          (sign2 (dot2 v y) * (if z = syndrome B y then 1 else 0)) *
            (sign2 (dot2 v y') * (if z = syndrome B y' then 1 else 0)) := by
    unfold shellSignSum
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
  rw [hexpand, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y' _
  calc
    _ = (sign2 (dot2 v y) * sign2 (dot2 v y')) *
        (∑ z : Fin n → ZMod 2,
          (if z = syndrome B y then (1 : ℝ) else 0) *
            (if z = syndrome B y' then 1 else 0)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = _ := by rw [two_ket_sum, sign_add, dot_add]

/-- The matrix of equation (145) is the Gram matrix of syndrome-layer
amplitudes. The equality includes inter-layer and intra-layer collisions. -/
theorem syndromeLayer_gram (B : Matrix (Fin m) (Fin n) (ZMod 2))
    (v : Fin m → ZMod 2) (k k' : Fin (L + 1)) :
    (∑ z, syndromeLayer B v k.val z * syndromeLayer B v k'.val z) = Mmatrix B v L k k' := by
  unfold syndromeLayer Mmatrix
  have he :
      (∑ z : Fin n → ZMod 2, (1 / Real.sqrt (m.choose k.val : ℝ) * shellSignSum B v k.val z) *
        (1 / Real.sqrt (m.choose k'.val : ℝ) * shellSignSum B v k'.val z)) =
      (1 / Real.sqrt (m.choose k.val : ℝ) * (1 / Real.sqrt (m.choose k'.val : ℝ))) *
        ∑ z, shellSignSum B v k.val z * shellSignSum B v k'.val z := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring
  rw [he, shellSignSum_gram, div_mul_div_comm, one_mul, ← Real.sqrt_mul (by positivity)]

private theorem idealState_real_layers (B : Matrix (Fin m) (Fin n) (ZMod 2))
    (v : Fin m → ZMod 2) (w : Fin (L + 1) → ℝ) (z : Fin n → ZMod 2) :
    idealState B (fun y => sign2C (dot2 v y)) w z =
      ((∑ k, w k * syndromeLayer B v k.val z : ℝ) : ℂ) := by
  have hsign (a : ZMod 2) : sign2C a = (sign2 a : ℂ) := by
    by_cases h : a = 0 <;> simp [sign2C, sign2, h]
  unfold idealState syndromeLayer shellSignSum
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ket, hsign,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : z = syndrome B y
  · simp [h, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  · simp [h]

/-- Lemma 10.1 for the source's binary DQI state, with arbitrary code
distance and the real weight vector of its finite source model. -/
theorem binary_dqi_normSq_eq_collisionGram (B : Matrix (Fin m) (Fin n) (ZMod 2))
    (v : Fin m → ZMod 2) (w : Fin (L + 1) → ℝ) :
    normSqFn (idealState B (fun y => sign2C (dot2 v y)) w) = quadForm (Mmatrix B v L) w := by
  unfold normSqFn Qatlib.Papers.DQIOptim24.MainResults.Source.inner quadForm
  simp only [idealState_real_layers, Complex.re_sum, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_ofReal]
  calc
    _ = ∑ z : Fin n → ZMod 2, ∑ k : Fin (L + 1), ∑ k' : Fin (L + 1),
        w k * (syndromeLayer B v k.val z * syndromeLayer B v k'.val z) * w k' := by
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k' _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k' _
      rw [← syndromeLayer_gram]
      simp only [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring

end Qatlib.Papers.DQIOptim24
