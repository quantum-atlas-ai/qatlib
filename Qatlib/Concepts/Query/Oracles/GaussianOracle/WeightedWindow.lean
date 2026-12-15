/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.Oracles.GaussianOracle.Straddle
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian amplitudes on a finite lattice window

The weight of a point is the exponential of minus pi times its
squared radius divided by the squared Gaussian width. Each point
has a product straddle state. When distinct points in the window
are separated in some grid coordinate, the straddle supports
are disjoint and the sum is normalized by the Gaussian square mass.
-/

@[expose] public section

namespace Qatlib.Concepts.GaussianOracle.WeightedWindow

open Qatlib.Concepts.GaussianOracle.Straddle
open scoped BigOperators

/-- The real inner product on a finite labelled register. -/
def overlap {α : Type*} (register : Finset α) (a b : α → ℝ) : ℝ :=
  ∑ j ∈ register, a j * b j

/-- A straddle amplitude vanishes outside its label box. -/
theorem pointAmp_zero_outside {n : ℕ} (ν : ℝ) (x : Fin n → ℝ)
    (j : Fin n → ℤ) (h : j ∉ labelBox ν x) :
    pointAmp ν x j = 0 := by
  classical
  have hn : ¬ ∀ i, j i ∈ labels ν (x i) := by
    simpa [labelBox, Fintype.mem_piFinset] using h
  obtain ⟨i, hi⟩ := not_forall.mp hn
  have hne : j i ≠ cell ν (x i) ∧ j i ≠ cell ν (x i) + 1 := by
    simpa [labels] using hi
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [amp, hne.1, hne.2]

/-- Over any register containing the point's label box, its encoded
state has squared norm one. -/
theorem point_overlap_self {n : ℕ} (ν : ℝ) (x : Fin n → ℝ)
    (register : Finset (Fin n → ℤ)) (hr : labelBox ν x ⊆ register) :
    overlap register (pointAmp ν x) (pointAmp ν x) = 1 := by
  unfold overlap
  rw [← Finset.sum_subset hr (fun j _ hj => by rw [pointAmp_zero_outside ν x j hj, zero_mul])]
  simpa only [pow_two] using pointAmp_mass ν x

/-- Overlapping two straddle states with a separating coordinate gives zero. -/
theorem point_overlap_zero {n : ℕ} (ν : ℝ) {x y : Fin n → ℝ}
    (register : Finset (Fin n → ℤ)) (hν : 0 < ν)
    (i : Fin n) (hi : 2 * ν ≤ |x i - y i|) :
    overlap register (pointAmp ν x) (pointAmp ν y) = 0 := by
  unfold overlap
  simp only [pointAmp_separated ν hν i hi, Finset.sum_const_zero]

/-- The paper's Gaussian amplitude in Euclidean coordinates. -/
noncomputable def weight {n : ℕ} (s : ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.exp (-Real.pi * (∑ i, x i ^ 2) / s ^ 2)

/-- The sum of squared Gaussian weights in the supplied finite window. -/
noncomputable def squareMass {n : ℕ} (s : ℝ) (points : Finset (Fin n → ℝ)) : ℝ :=
  ∑ x ∈ points, weight s x ^ 2

/-- The finite Gaussian superposition with its normalization factor. -/
noncomputable def windowAmp {n : ℕ} (s ν : ℝ) (points : Finset (Fin n → ℝ))
    (label : Fin n → ℤ) : ℝ :=
  (∑ x ∈ points, weight s x * pointAmp ν x label) / Real.sqrt (squareMass s points)

/-- The inner product of two point sums expands into their pairwise
register overlaps. -/
theorem overlap_expand {α β : Type*}
    (points : Finset α) (register : Finset β) (w : α → ℝ) (a : α → β → ℝ) :
    overlap register (fun j => ∑ x ∈ points, w x * a x j)
      (fun j => ∑ y ∈ points, w y * a y j) =
    ∑ x ∈ points, ∑ y ∈ points, (w x * w y) * overlap register (a x) (a y) := by
  unfold overlap
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The Gaussian window is normalized on the finite register when
distinct points have disjoint straddle support. -/
theorem window_normalized {n : ℕ} (s ν : ℝ) (points : Finset (Fin n → ℝ))
    (register : Finset (Fin n → ℤ)) (hs : points.Nonempty) (hν : 0 < ν)
    (hregister : ∀ x ∈ points, labelBox ν x ⊆ register)
    (hsep : ∀ x ∈ points, ∀ y ∈ points, x ≠ y →
      ∃ i, 2 * ν ≤ |x i - y i|) :
    overlap register (windowAmp s ν points) (windowAmp s ν points) = 1 := by
  classical
  have hg : 0 < squareMass s points := by
    unfold squareMass
    obtain ⟨x, hx⟩ := hs
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨x, hx, pow_pos (Real.exp_pos _) _⟩
  have hraw :
      overlap register (fun j => ∑ x ∈ points, weight s x * pointAmp ν x j)
        (fun j => ∑ x ∈ points, weight s x * pointAmp ν x j) = squareMass s points := by
    rw [overlap_expand]
    unfold squareMass
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.sum_eq_single x]
    · rw [point_overlap_self ν x register (hregister x hx), mul_one, pow_two]
    · intro y hy hne
      obtain ⟨i, hi⟩ := hsep x hx y hy hne.symm
      rw [point_overlap_zero ν register hν i hi, mul_zero]
    · exact fun h => (h hx).elim
  simp only [overlap, windowAmp, div_mul_div_comm, ← Finset.sum_div]
  change overlap register _ _ / (Real.sqrt (squareMass s points) *
    Real.sqrt (squareMass s points)) = 1
  rw [hraw, Real.mul_self_sqrt hg.le, div_self hg.ne']

end Qatlib.Concepts.GaussianOracle.WeightedWindow
