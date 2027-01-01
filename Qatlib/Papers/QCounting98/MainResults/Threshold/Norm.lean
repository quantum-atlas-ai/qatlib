/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Threshold.Edges

@[expose] public section

/-!
# A degree-balanced eigenvector for the threshold adversary
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Threshold

open Finset
open Qatlib.Concepts.GraphConnect.LowerReduct
open scoped Matrix.Norms.L2Operator

variable {N t : ℕ} {s r : Finset (Fin N)}

open Matrix

/-- Adjacency matrix for distinguishing the layers of sizes `t` and `t+1`. -/
def boundaryMatrix (N t : ℕ) : Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ :=
  relationMatrix (adjacent t)

/-- Symmetry of the edge relation gives a Hermitian witness. -/
theorem boundary_hermitian (N t : ℕ) : (boundaryMatrix N t).IsHermitian := by
  ext s r
  simp only [conjTranspose_apply, boundaryMatrix, relationMatrix, apply_ite star, star_one,
    star_zero]
  by_cases h : s ∈ adjacent t r
  · rw [ite_eq_left h, ite_eq_left (adjacent_symm.mp h)]
  rw [ite_eq_right h, ite_eq_right (mt adjacent_symm.mp h)]

/-- The row acts by summation over exactly its neighbours. -/
theorem boundary_row (v : Finset (Fin N) → ℂ) :
    (boundaryMatrix N t *ᵥ v) s = ∑ r ∈ adjacent t s, v r := by
  change (∑ r, (if r ∈ adjacent t s then (1 : ℂ) else 0) * v r) = _
  simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  simp

private def weight (t : ℕ) (s : Finset (Fin N)) : ℂ :=
  if s.card = t then Real.sqrt (N - t : ℕ)
  else if s.card = t + 1 then Real.sqrt (t + 1 : ℕ)
  else 0

private theorem weight_mul :
    (boundaryMatrix N t *ᵥ weight t) s =
      (Real.sqrt (N - t : ℕ) * Real.sqrt (t + 1 : ℕ) : ℝ) * weight t s := by
  rw [boundary_row]
  by_cases hl : s.card = t
  · have hh : ∀ r ∈ adjacent t s, weight t r = (Real.sqrt (t + 1 : ℕ) : ℂ) := by
      intro r hr
      have hr' : r.card = t + 1 := by have := adjacent_weights hr; omega
      rw [weight, ite_eq_right (by omega), ite_eq_left hr']
    rw [sum_congr rfl hh, sum_const, lower_degree hl, nsmul_eq_mul,
      weight, ite_eq_left hl, Complex.ofReal_mul]
    have h := congrArg Complex.ofReal (Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (N - t)))
    rw [Complex.ofReal_pow, Complex.ofReal_natCast] at h
    rw [← h]
    ring
  by_cases hu : s.card = t + 1
  · have hh : ∀ r ∈ adjacent t s, weight t r = (Real.sqrt (N - t : ℕ) : ℂ) := by
      intro r hr
      have hr' : r.card = t := by have := adjacent_weights hr; omega
      rw [weight, ite_eq_left hr']
    rw [sum_congr rfl hh, sum_const, upper_degree hu, nsmul_eq_mul,
      weight, ite_eq_right hl, ite_eq_left hu, Complex.ofReal_mul]
    have h := congrArg Complex.ofReal (Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (t + 1)))
    rw [Complex.ofReal_pow, Complex.ofReal_natCast] at h
    rw [← h]
    ring
  simp [adjacent, weight, hl, hu]

/-- The product of the two layer degrees gives the squared witness eigenvalue. -/
theorem lower_norm (ht : t < N) :
    Real.sqrt (N - t : ℕ) * Real.sqrt (t + 1 : ℕ) ≤ ‖boundaryMatrix N t‖ := by
  let v : EuclideanSpace ℂ (Finset (Fin N)) := WithLp.toLp 2 (weight t)
  have hv : v ≠ 0 := by
    obtain ⟨s, _, hs⟩ := exists_subset_card_eq
      (s := (univ : Finset (Fin N))) (n := t) (by simpa using ht.le)
    intro h
    have h' : weight t s = 0 := congrArg (fun w : EuclideanSpace ℂ (Finset (Fin N)) => w s) h
    rw [weight, ite_eq_left hs] at h'
    have hpos := Nat.sub_pos_of_lt ht
    exact Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hpos)).ne' h'
  let d := Real.sqrt (N - t : ℕ) * Real.sqrt (t + 1 : ℕ)
  have he : (EuclideanSpace.equiv _ ℂ).symm (boundaryMatrix N t *ᵥ WithLp.ofLp v) =
      (d : ℂ) • v := by
    ext s
    exact weight_mul (N := N) (t := t) (s := s)
  have h := Matrix.l2_opNorm_mulVec (boundaryMatrix N t) v
  rw [he, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by unfold d; positivity)] at h
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hv)).mp h

end Qatlib.Papers.QCounting98.MainResults.Threshold
