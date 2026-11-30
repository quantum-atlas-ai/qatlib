/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Density blocks of a phase oracle

The two legal words are 01 and 10. Index a basis state by its address and
its input word, with the Fourier label fixed to 1. All amplitudes and density
entries here are real rational numbers. The block identity is entrywise and
works with arbitrary finite address and word types.
-/

namespace Qatlib.Papers.NegWeights06

open Matrix

/-- The printed mask compares the two input words within the same address block. -/
def phaseDifferenceMask {A X : Type*} [DecidableEq A] (bits : X → A → Bool)
    (u v : A × X) : ℚ :=
  if u.1 = v.1 ∧ bits u.2 u.1 ≠ bits v.2 u.1 then 1 else 0

/-- Retain entries with the same address on both sides. -/
def sameAddress {A X : Type*} [DecidableEq A]
    (M : Matrix (A × X) (A × X) ℚ) : Matrix (A × X) (A × X) ℚ :=
  fun u v => if u.1 = v.1 then M u v else 0

/-- The sign applied by the Boolean phase oracle at one address and input. -/
def addressSign {A X : Type*} (bits : X → A → Bool) (u : A × X) : ℚ :=
  if bits u.2 u.1 then -1 else 1

/-- The difference between the input density and its conjugate by the phase oracle. -/
def densityDifference {A X : Type*} (bits : X → A → Bool)
    (ρ : Matrix (A × X) (A × X) ℚ) : Matrix (A × X) (A × X) ℚ :=
  fun u v => ρ u v - addressSign bits u * ρ u v * addressSign bits v

/-- After projecting onto the same-address blocks, the printed mask does preserve
every entry of the density difference. -/
theorem same_address_density_mask {A X : Type*} [DecidableEq A]
    (bits : X → A → Bool) (ρ : Matrix (A × X) (A × X) ℚ) (u v : A × X) :
    sameAddress (densityDifference bits ρ) u v =
      sameAddress (densityDifference bits ρ) u v * phaseDifferenceMask bits u v := by
  obtain ⟨i, x⟩ := u
  obtain ⟨j, y⟩ := v
  by_cases h : i = j
  · subst j
    by_cases hb : bits x i = bits y i
    · cases hx : bits x i <;> cases hy : bits y i <;>
        simp_all [sameAddress, densityDifference, phaseDifferenceMask, addressSign]
    · simp [sameAddress, phaseDifferenceMask, hb]
  · simp [sameAddress, h]

/-- The two input words in order 01, 10. -/
def twoWords (x i : Fin 2) : Bool := decide (x ≠ i)

/-- The density of the uniform joint pure state of the two addresses and the two words. -/
def uniformDensity : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ :=
  fun _ _ => 1 / 4

/-- The cross-address entry for the first word changes by one half and is
annihilated by the printed mask. -/
theorem two_address_cross_block :
    densityDifference twoWords uniformDensity (0, 0) (1, 0) = 1 / 2 ∧
    phaseDifferenceMask twoWords (0, 0) (1, 0) = 0 := by
  decide +kernel

/-- Progress read against the adversary matrix that flips the two words at each
address. Its coordinate filters are also the two-word flip. -/
def twoAddressProgress (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ) : ℚ :=
  ρ (0, 0) (0, 1) + ρ (0, 1) (0, 0) + ρ (1, 0) (1, 1) + ρ (1, 1) (1, 0)

/-- For any real rational pure state of squared norm one in this two-address
model, the projected change in progress has absolute value at most 2. -/
theorem two_address_projected_progress_bound (a b c d : ℚ)
    (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    let ψ : Fin 2 × Fin 2 → ℚ := fun u => ![![a, b], ![c, d]] u.1 u.2
    let ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ := fun u v => ψ u * ψ v
    |twoAddressProgress (sameAddress (densityDifference twoWords ρ))| ≤ 2 := by
  dsimp only
  simp [twoAddressProgress, sameAddress, densityDifference, twoWords, addressSign]
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (a + b), sq_nonneg (c + d)]
  · nlinarith [sq_nonneg (a - b), sq_nonneg (c - d)]

/-- On this input projection leaves the progress change equal to 2. This attains
the one-query bound, since both coordinate filters are swaps of operator norm 1. -/
theorem two_address_projected_progress :
    twoAddressProgress uniformDensity = 1 ∧
    twoAddressProgress (uniformDensity - densityDifference twoWords uniformDensity) = -1 ∧
    twoAddressProgress (sameAddress (densityDifference twoWords uniformDensity)) = 2 := by
  decide +kernel

end Qatlib.Papers.NegWeights06
