/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TensorHyper20.PhysicalTHC.PhysicalModes
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Normalizing the orbitals of a tensor hypercontraction

In [LeeEtAl2021], Section II.3, the auxiliary orbitals in Equation (4) may be
normalized separately by absorbing their squared norms into the couplings.
This preserves the tensor entries and the corresponding occupation-product
Coulomb operator. A zero orbital may be filled with a unit coordinate vector
because all rescaled couplings attached to it vanish.

[Versioned source](https://arxiv.org/html/2011.03494v3)
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.TensorHyper20.ThcFactors

open scoped BigOperators
open Qatlib.Papers.TensorHyper20.PhysicalTHC.PhysicalModes

variable {N M : ℕ}

/-- The squared Euclidean norm of one auxiliary orbital. -/
def orbitalSquaredNorm (χ : Fin M → Fin N → ℝ) (μ : Fin M) : ℝ :=
  ∑ p, χ μ p ^ 2

/-- Normalize a nonzero orbital or fill a zero orbital with one fixed basis vector. -/
def normalizedOrbital (χ : Fin M → Fin N → ℝ) (base : Fin N) (μ : Fin M) (p : Fin N) : ℝ :=
  if orbitalSquaredNorm χ μ = 0 then
    if p = base then 1 else 0
  else χ μ p / Real.sqrt (orbitalSquaredNorm χ μ)

/-- Absorb the squared norms from the two auxiliary indices into their coupling. -/
def rescaledCoupling (χ : Fin M → Fin N → ℝ) (ζ : Fin M → Fin M → ℝ)
    (μ ν : Fin M) : ℝ :=
  ζ μ ν * orbitalSquaredNorm χ μ * orbitalSquaredNorm χ ν

/-- An orbital's squared norm is nonnegative. -/
private theorem orbital_squared_norm_nonneg (χ : Fin M → Fin N → ℝ) (μ : Fin M) :
    0 ≤ orbitalSquaredNorm χ μ :=
  Finset.sum_nonneg fun p _ => sq_nonneg (χ μ p)

/-- A zero squared norm forces every orbital coordinate to vanish. -/
private theorem coordinate_eq_zero_of_norm_zero (χ : Fin M → Fin N → ℝ) (μ : Fin M)
    (h : orbitalSquaredNorm χ μ = 0) (p : Fin N) : χ μ p = 0 := by
  have hp : χ μ p ^ 2 ≤ orbitalSquaredNorm χ μ :=
    Finset.single_le_sum (fun q _ => sq_nonneg (χ μ q)) (Finset.mem_univ p)
  rw [h] at hp
  exact sq_eq_zero_iff.mp (le_antisymm hp (sq_nonneg _))

/-- Every rescaled auxiliary orbital has Euclidean norm one. -/
theorem normalized_orbital_squared_norm (χ : Fin M → Fin N → ℝ) (base : Fin N) (μ : Fin M) :
    ∑ p, normalizedOrbital χ base μ p ^ 2 = 1 := by
  by_cases h : orbitalSquaredNorm χ μ = 0
  · have he (p : Fin N) : normalizedOrbital χ base μ p ^ 2 =
        if p = base then (1 : ℝ) else 0 := by
      by_cases hp : p = base <;> simp [normalizedOrbital, h, hp]
    simp [he]
  · simp only [normalizedOrbital, ite_eq_right h, div_pow]
    rw [← Finset.sum_div, Real.sq_sqrt (orbital_squared_norm_nonneg χ μ)]
    exact div_self h

/-- The rescaling preserves symmetry of the auxiliary coupling matrix. -/
theorem rescaled_coupling_symmetric (χ : Fin M → Fin N → ℝ) (ζ : Fin M → Fin M → ℝ)
    (hsym : ∀ μ ν, ζ μ ν = ζ ν μ) (μ ν : Fin M) :
    rescaledCoupling χ ζ μ ν = rescaledCoupling χ ζ ν μ := by
  rw [rescaledCoupling, rescaledCoupling, hsym μ ν]
  ring

/-- A pair of normalized coordinates together with the removed squared norm
gives the original pair of coordinates. -/
private theorem scaled_normalized_pair (χ : Fin M → Fin N → ℝ) (base : Fin N)
    (μ : Fin M) (p q : Fin N) :
    orbitalSquaredNorm χ μ * normalizedOrbital χ base μ p * normalizedOrbital χ base μ q =
      χ μ p * χ μ q := by
  by_cases h : orbitalSquaredNorm χ μ = 0
  · simp [h, coordinate_eq_zero_of_norm_zero χ μ h p]
  · have hnonneg := orbital_squared_norm_nonneg χ μ
    have hsqrt : Real.sqrt (orbitalSquaredNorm χ μ) ≠ 0 :=
      (Real.sqrt_pos_of_pos (lt_of_le_of_ne hnonneg (Ne.symm h))).ne'
    simp only [normalizedOrbital, ite_eq_right h]
    calc
      _ = (Real.sqrt (orbitalSquaredNorm χ μ)) ^ 2 *
          (χ μ p / Real.sqrt (orbitalSquaredNorm χ μ)) *
          (χ μ q / Real.sqrt (orbitalSquaredNorm χ μ)) := by rw [Real.sq_sqrt hnonneg]
      _ = _ := by field_simp [hsqrt]

/-- Each quartic THC summand is unchanged by the orbital normalization. -/
theorem rescaled_quartic (χ : Fin M → Fin N → ℝ) (ζ : Fin M → Fin M → ℝ)
    (base : Fin N) (μ ν : Fin M) (p q r s : Fin N) :
    normalizedOrbital χ base μ p * normalizedOrbital χ base μ q *
      normalizedOrbital χ base ν r * normalizedOrbital χ base ν s * rescaledCoupling χ ζ μ ν =
      χ μ p * χ μ q * χ ν r * χ ν s * ζ μ ν := by
  calc
    _ = (orbitalSquaredNorm χ μ * normalizedOrbital χ base μ p * normalizedOrbital χ base μ q) *
        (orbitalSquaredNorm χ ν * normalizedOrbital χ base ν r * normalizedOrbital χ base ν s) *
        ζ μ ν := by unfold rescaledCoupling; ring
    _ = _ := by rw [scaled_normalized_pair, scaled_normalized_pair]; ring

/-- The physical Coulomb operator is unchanged under the exact normalization
of the auxiliary orbitals and the compensating coupling rescaling. -/
theorem normalized_coulomb_eq (χ : Fin M → Fin N → ℝ) (ζ : Fin M → Fin M → ℝ) (base : Fin N) :
    diagonalCoulomb (normalizedOrbital χ base) (rescaledCoupling χ ζ) = diagonalCoulomb χ ζ := by
  simp only [physical_coulomb_eq, factorizedCoulomb, rescaled_quartic]

end Qatlib.Papers.TensorHyper20.ThcFactors
