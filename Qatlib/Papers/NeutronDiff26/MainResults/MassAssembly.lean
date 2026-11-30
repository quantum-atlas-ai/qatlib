/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NeutronDiff26.MainResults.CubeMassSpectrum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Assembly bounds for weighted trilinear mass matrices

Each cell restriction maps global coefficients to the eight local coefficients.
The assembled mass matrix is a sum of the local mass matrices pulled back
through these restrictions. Its Rayleigh form is bounded by the weighted
sum of squared local coefficient norms. This is the assembly estimate used
in [arXiv:2604.05098v2](https://arxiv.org/abs/2604.05098v2), Theorems 3 and 4.
The mesh-specific incidence counts and identification of the zero block
of the fission matrix require separate geometric arguments.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.NeutronDiff26.MainResults

open Matrix
open Qatlib.Papers.NeutronDiff26.MainResults.Framework

/-- The assembled weighted mass matrix. Zero weights omit a cell, while a
zero row of a restriction can encode a vertex with prescribed zero data. -/
def assembledMass {cell node : Type*} [Fintype cell] [Fintype node]
    (h : ℝ) (R : cell → Matrix Cube8 node ℝ) (w : cell → ℝ) : Matrix node node ℝ :=
  ∑ t, w t • ((R t)ᵀ * cubeMassMatrix h * R t)

/-- The weighted incidence form of the cell restrictions, with the element
mass matrix replaced by the identity. -/
def weightedIncidence {cell node : Type*} [Fintype cell] [Fintype node]
    (R : cell → Matrix Cube8 node ℝ) (w : cell → ℝ) : Matrix node node ℝ :=
  ∑ t, w t • ((R t)ᵀ * R t)

/-- Expresses the quadratic form by a dot product with a matrix-vector multiplication. -/
private theorem rayleigh_eq_dot_mulVec {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (x : n → ℝ) : rayleigh A x = x ⬝ᵥ (A *ᵥ x) := by
  simp only [rayleigh, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

/-- The diagonal quadratic form of the identity is the Euclidean squared norm. -/
private theorem dot_self_eq_sumSq {n : Type*} [Fintype n] (x : n → ℝ) :
    x ⬝ᵥ x = sumSq x := by
  simp only [dotProduct, sumSq, pow_two]

/-- Pulling back element mass matrices with nonnegative weights preserves
the sharp local bounds relative to the weighted incidence form. The
constants are uniform in the restrictions, weights and number of cells. -/
theorem assembled_mass_sandwich {cell node : Type*} [Fintype cell] [Fintype node]
    (h : ℝ) (hh : 0 < h) (R : cell → Matrix Cube8 node ℝ) (w : cell → ℝ)
    (hw : ∀ t, 0 ≤ w t) :
    Sandwiched (assembledMass h R w) (weightedIncidence R w) (h ^ 3 / 216) (h ^ 3 / 8) := by
  intro x
  simp only [assembledMass, weightedIncidence, rayleigh_eq_dot_mulVec,
    Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, dot_self_eq_sumSq, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro t _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by
      rw [dotProduct_comm, ← rayleigh_eq_dot_mulVec]
      exact (cube_mass_rayleigh_between h hh (R t *ᵥ x)).1) (hw t)
  · apply Finset.sum_le_sum
    intro t _
    rw [mul_left_comm (h ^ 3 / 8)]
    exact mul_le_mul_of_nonneg_left (by
      rw [dotProduct_comm, ← rayleigh_eq_dot_mulVec]
      exact (cube_mass_rayleigh_between h hh (R t *ᵥ x)).2) (hw t)

/-- A uniform Euclidean bracket for the weighted incidence form yields
an `h³` Rayleigh bracket for the assembled mass matrix. This applies to
absorption and to the fission block spanned by vertices incident to
positive-weight cells, given the incidence bounds on those spaces. -/
theorem assembled_mass_rayleigh_between {cell node : Type*} [Fintype cell] [Fintype node]
    (R : cell → Matrix Cube8 node ℝ) (w : cell → ℝ)
    (hw : ∀ t, 0 ≤ w t) (lo hi : ℝ)
    (hI : RayleighBetween (weightedIncidence R w) lo hi) :
    ∀ h : ℝ, 0 < h →
      RayleighBetween (assembledMass h R w) ((h ^ 3 / 216) * lo) ((h ^ 3 / 8) * hi) := by
  intro h hh x
  obtain ⟨hl, hu⟩ := assembled_mass_sandwich h hh R w hw x
  obtain ⟨hil, hiu⟩ := hI x
  refine ⟨?_, ?_⟩
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hil (by positivity)).trans hl
  · rw [mul_assoc]
    exact hu.trans (mul_le_mul_of_nonneg_left hiu (by positivity))

end Qatlib.Papers.NeutronDiff26.MainResults
