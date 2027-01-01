/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.FullMode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform inverse-polynomial separation for eigenvectors outside the weight sector
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning

open Real Coherent Tunneling Matrix Finset Triple ActionRate
variable {n i j k q : ℕ} {s t u v : ℝ}

open Annealing WeightSector
variable {x y : Bits n → ℝ} {z w : Bits n} {d E₀ μ g : ℝ}
open StrongField (clip basis_dot basis_injective)
variable {V₀ : ℕ → ℝ} {v : Fin (n+1) → ℝ}

private theorem adjacent_bound (h : Mode q n s V₀) (i : Fin n) (z : Bits n) :
    field n s/2*(basis n *ᵥ clip n V₀) z ≤
      size q n*(basis n *ᵥ clip n V₀) (Annealing.flip i z) := by
  let w := Annealing.flip i z
  have he := reference_rows h w
  have hh := single_le_sum (f := fun j => (basis n *ᵥ clip n V₀) (Annealing.flip j w))
    (fun j _ => (lifted_positive h _).le) (mem_univ i)
  have hf := (field_lower h.1 h.time.2).1.trans_le (field_lower h.1 h.time.2).2
  rw [show Annealing.flip i w = z from flip_twice i z] at hh
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ field n s/2)).trans
    (he.symm.trans_le (mul_le_mul_of_nonneg_right (diagonal_cap h w) (lifted_positive h w).le))

private theorem large_field (h : Mode q n s V₀) (hf : 1 ≤ field n s)
    (hy : CubeRow q n s μ y) (hy' : y ≠ 0) {i : Fin n}
    (hm : ∀ z, y z ≠ 0 → y (Annealing.flip i z) = 0) :
    spacing q n ≤ μ-lowest q n s V₀ := by
  obtain ⟨z,hz,hmax⟩ := maximum (lifted_positive h) hy'
  have hx := lifted_positive h z
  have hw := lifted_positive h (Annealing.flip i z)
  have he := zero_neighbor (reference_rows h) (lifted_positive h) hy (zero_le_one.trans hf)
    hz hmax (hm z (abs_pos.mp hz))
  have hn := h.1
  have hp : 0 < size q n := by unfold size; positivity
  rw [spacing,inv_le_iff_one_le_mul₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hx
  linarith only [adjacent_bound h i z,mul_le_mul_of_nonneg_right hf hx.le,
    mul_le_mul_of_nonneg_left he hp.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf hw.le) hp.le]

private theorem small_field (hn : 64 ≤ n) (h : Mode q n s V₀) (hf : field n s < 1)
    (hy : CubeRow q n s μ y) (hy' : y ≠ 0) (hm : ∀ z, y z ≠ 0 → 0 < hammingWeight z) :
    spacing q n ≤ μ-lowest q n s V₀ := by
  obtain ⟨z,hz,hmax⟩ := maximum (x := fun _ => 1) (fun _ => zero_lt_one) hy'
  simp only [mul_one] at hmax
  have hp := (field_lower h.1 h.time.2).1.trans_le (field_lower h.1 h.time.2).2
  have hh := sum_le_sum (s := univ) fun i _ => hmax (Annealing.flip i z)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have hu := (hy.absolute hp.le z).trans
    (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [← mul_assoc] at hu
  have hw := le_of_mul_le_mul_right hu hz
  have h₀ : (64:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 2 ≤ (Nat.choose (n-1) 2:ℝ) := by
    rw [Nat.cast_choose_two ℝ,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    nlinarith
  have hs : 1/2 ≤ s := by
    unfold field at hf
    linarith only [hf,mul_le_mul_of_nonneg_left hd (sub_pos.mpr h.time.2).le]
  have hi : (1:ℝ) ≤ hammingWeight z := by exact_mod_cast hm z (abs_pos.mp hz)
  have hc : (n:ℝ)^2/24 ≤ cost13 q n (hammingWeight z) :=
    (by linarith only [mul_le_mul_of_nonneg_left hi (sq_nonneg (n:ℝ))] :
      (n:ℝ)^2/24 ≤ (n:ℝ)^2*hammingWeight z/24).trans (cubic_lower h.1 h.2.1 (weight_le z))
  have hb := mul_le_mul hs hc (by positivity) h.time.1
  have hg := energy_upper h.ground
  apply (spacing_bounds q (by omega : 0 < n)).2.trans
  unfold lowest
  change field n s*(n/2)+s*cost13 q n (hammingWeight z)-μ ≤ _ at hw
  linarith only [hw,hg,hb,mul_le_mul_of_nonneg_right hf.le (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg n),h₀]

/-- Any full-space eigenvector that fails symmetry under a transposition
lies an explicit positive energy above the lowest symmetric level. -/
theorem outside (hn : 64 ≤ n) (h : Mode q n s V₀)
    (hy : CubeRow q n s μ y) {i j : Fin n} (hne : i ≠ j) (hz : skew y i j ≠ 0) :
    spacing q n ≤ μ-lowest q n s V₀ := by
  rcases le_or_gt 1 (field n s) with hf|hf
  · exact large_field h hf (hy.skew i j) hz (i := i) (fun _ he => (skew_neighbor hne he).2)
  exact small_field hn h hf (hy.skew i j) hz (fun _ he => (skew_neighbor hne he).1)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
