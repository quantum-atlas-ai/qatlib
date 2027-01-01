/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Variational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A gap forces overlap with any low-energy trial

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {V : Type} [Fintype V] [DecidableEq V] {H A B : Matrix V V ℝ}
variable {x y u v z : V → ℝ} {E F G a b c d t s : ℝ}


omit [DecidableEq V] in
/-- Every coordinate of a normalized real vector has squared modulus at most one. -/
theorem coordinate_le_one (hx : x ⬝ᵥ x = 1) (i : V) : x i ^ 2 ≤ 1 := by
  have h := Finset.single_le_sum (f := fun j => x j * x j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [sq,← hx]
  exact h

variable [Nonempty V]

/-- Any unit trial with energy at most three quarters of a gap above the bottom
has squared overlap at least one quarter with the selected ground state. -/
theorem overlap_quarter (h : H.IsHermitian) {g : ℝ} (hg : 0 < g)
    (hgap : g ≤ second h - low h) (hx : x ⬝ᵥ x = 1)
    (hxH : qform H x ≤ low h + 3*g/4) : 1/4 ≤ (x ⬝ᵥ ground h)^2 := by
  have hp := penalty h x
  rw [hx,mul_one] at hp
  by_contra! he
  have hn : 0 < second h - low h := hg.trans_le hgap
  linarith [mul_lt_mul_of_pos_left he hn]

/-- The energy difference times the ground overlap is exactly the
matrix element of the perturbation. -/
theorem ground_shift (ha : A.IsHermitian) (hb : B.IsHermitian) :
    (low hb - low ha)*(ground hb ⬝ᵥ ground ha) =
    ground hb ⬝ᵥ (B *ᵥ ground ha) - ground hb ⬝ᵥ (A *ᵥ ground ha) := by
  rw [move hb,ground_eq hb,ground_eq ha,dotProduct_smul,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,dotProduct_comm (ground ha) (ground hb),sub_mul]

/-- A perturbation at a single site of strength at most N costs
a minimum amount of probability mass at that site in the comparison ground state. -/
theorem site_cost (ha : A.IsHermitian) (hb : B.IsHermitian) (i : V)
    {r g N : ℝ} (hg : 0 < g) (hr : 0 ≤ r) (hN : r ≤ N)
    (hgap : g ≤ second ha - low ha)
    (hd : g/2 ≤ low hb - low ha) (hu : low hb - low ha ≤ 3*g/4)
    (hR : ∀ u v : V → ℝ, u ⬝ᵥ (B *ᵥ v) - u ⬝ᵥ (A *ᵥ v) = r*u i*v i) :
    g^2/16 ≤ N^2 * (ground hb i)^2 := by
  have hx : qform A (ground hb) ≤ low ha + 3*g/4 := by
    have h := hR (ground hb) (ground hb)
    rw [ground_eq hb,dotProduct_smul,smul_eq_mul,ground_unit,mul_one] at h
    unfold qform
    nlinarith [mul_nonneg hr (sq_nonneg (ground hb i))]
  have hq := overlap_quarter ha hg hgap (ground_unit hb) hx
  have hs := ground_shift ha hb
  rw [hR] at hs
  calc
    _ = (g/2)^2 * (1/4) := by ring
    _ ≤ (low hb - low ha)^2 * (ground hb ⬝ᵥ ground ha)^2 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hd _) hq (by norm_num) (sq_nonneg _)
    _ = r^2 * (ground hb i)^2 * (ground ha i)^2 := by
      rw [← mul_pow,hs,mul_pow,mul_pow]
    _ ≤ r^2 * (ground hb i)^2 * 1 :=
      mul_le_mul_of_nonneg_left (coordinate_le_one (ground_unit ha) i) (by positivity)
    _ ≤ _ := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hN _) (sq_nonneg _)

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
