/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspBasisUniqueness
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspSmithKernelColumns
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspTriangularOutput

@[expose] public section

/-!
# Computing the canonical basis from a rational coordinate table

[Kitaev1995], Sections 1 and 4. Compute the integer kernel columns
from the decoded rational table, clear rows to obtain a
triangular basis, and take the prescribed Euclidean remainders.
The resulting program takes only the finite rational table as
input and returns the columns in Equation (1).
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath
open scoped BigOperators

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Run the descending Euclidean passes on the computed Smith generators. -/
def aspComputedTriangularBasis {k m : ℕ} (b : Fin m → Fin k → ℚ) :
    Fin k → AspLattice k :=
  aspEliminateColumns (aspRowModulus b) k (aspComputedStabilizerGenerators b)

/-- Compute the canonical basis from the measured rational table. -/
def aspComputedCanonicalBasis {k m : ℕ} (b : Fin m → Fin k → ℚ) :
    Fin k → AspLattice k :=
  let T := aspComputedTriangularBasis b
  fun j => aspReduceUpper T j.val (T j)

/-- The Smith generators contain every modulus multiple for any
input table, independently of the measurement success event. -/
theorem asp_computed_generators_contains_modulus {k m : ℕ} (b : Fin m → Fin k → ℚ)
    (g : AspLattice k) :
    (aspRowModulus b : ℤ) • g ∈ aspGeneratorLattice (aspComputedStabilizerGenerators b) := by
  apply (asp_generator_lattice_iff _ _).mpr
  apply (asp_computed_modular_rows_exact _ _).mp
  intro i
  refine ⟨∑ j : Fin k, g j * aspModularRow b i j, ?_⟩
  simp only [Pi.smul_apply, Int.zsmul_eq_mul, mul_assoc, Finset.mul_sum]

/-- For every rational table the actual output is a linearly independent
family in the canonical form. It spans exactly the modular solution
lattice. Its positive pivots divide the input modulus. -/
theorem asp_computed_canonical_basis_correct {k m : ℕ} (b : Fin m → Fin k → ℚ) :
    let B := aspComputedCanonicalBasis b
    LinearIndependent ℤ B ∧
    (∀ j, 0 < B j j ∧ B j j ∣ (aspRowModulus b : ℤ)) ∧
    (∀ j i, j < i → B j i = 0) ∧
    (∀ j i, i < j → 0 ≤ B j i ∧ B j i < B i i) ∧
    ∀ g, g ∈ aspGeneratorLattice B ↔ ∀ i, (aspRowModulus b : ℤ) ∣
      ∑ j : Fin k, g j * aspModularRow b i j := by
  let T := aspComputedTriangularBasis b
  let B := aspComputedCanonicalBasis b
  obtain ⟨hT,hdiag,hbelow⟩ := asp_eliminate_columns_correct (aspRowModulus b)
    (asp_row_modulus_pos b) k (aspComputedStabilizerGenerators b)
    (asp_computed_generators_contains_modulus b)
  change aspGeneratorLattice T = _ at hT
  change (∀ j, 0 < T j j ∧ T j j ∣ (aspRowModulus b : ℤ)) at hdiag
  change (∀ j i, j < i → T j i = 0) at hbelow
  obtain ⟨hD,hB,hU,hS⟩ :=
    asp_normalized_triangular_generators T (fun j => (hdiag j).1) hbelow
  change (∀ j, B j j = T j j) at hD
  change (∀ j i, j < i → B j i = 0) at hB
  change aspGeneratorLattice B = aspGeneratorLattice T at hS
  have hd (j : Fin k) : 0 < B j j ∧ B j j ∣ (aspRowModulus b : ℤ) :=
    (hD j).symm ▸ hdiag j
  refine ⟨asp_triangular_linear_independent B (fun j => (hd j).1.ne') hB, hd, hB, hU, ?_⟩
  intro g
  change g ∈ aspGeneratorLattice B ↔ _
  rw [hS,hT]
  exact (asp_generator_lattice_iff _ _).trans (asp_computed_modular_rows_exact b g).symm

/-- For every rational table the program's result is the unique
upper-triangular family with positive pivots and reduced upper
entries which spans the modular solution lattice. -/
theorem asp_computed_canonical_basis_unique {k m : ℕ} (b : Fin m → Fin k → ℚ)
    (C : Fin k → AspLattice k)
    (hD : ∀ j, 0 < C j j) (hT : ∀ j i, j < i → C j i = 0)
    (hU : ∀ j i, i < j → 0 ≤ C j i ∧ C j i < C i i)
    (hS : ∀ g, g ∈ aspGeneratorLattice C ↔ ∀ i, (aspRowModulus b : ℤ) ∣
      ∑ j : Fin k, g j * aspModularRow b i j) :
    aspComputedCanonicalBasis b = C := by
  obtain ⟨_,hBC,hB,hR,hL⟩ := asp_computed_canonical_basis_correct b
  apply asp_canonical_basis_unique _ C (fun j => (hBC j).1) hD hB hT hR hU
  change aspGeneratorLattice (aspComputedCanonicalBasis b) = aspGeneratorLattice C
  ext g
  exact (hL g).trans (hS g).symm

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
