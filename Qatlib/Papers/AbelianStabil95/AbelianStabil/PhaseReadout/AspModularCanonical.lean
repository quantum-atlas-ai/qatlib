/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspCanonicalRecovery
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspColumnBitBounds
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspModularElimination

@[expose] public section

/-!
# Modulus-controlled canonical recovery

[Kitaev1995], Sections 1 and 4. The counted modular elimination
gives the same canonical answer as the original Euclidean
column passes. The final remainder normalization inherits
a polynomial bit bound from the counted triangular output.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Run modulus-controlled elimination on the computed kernel generators
and keep both the resulting triangular family and the division count. -/
def aspComputedModularTriangle {k m : ℕ} (b : Fin m → Fin k → ℚ) :
    (Fin k → AspLattice k) × ℕ :=
  aspEliminateModularColumns (aspRowModulus b) k (k+m) (aspComputedStabilizerGenerators b)

/-- Compute the normal form using the modulus-controlled triangular family. -/
def aspComputedModularCanonical {k m : ℕ} (b : Fin m → Fin k → ℚ) :
    Fin k → AspLattice k :=
  let T := (aspComputedModularTriangle b).1
  fun j => aspReduceUpper T j.val (T j)

/-- The modulus-controlled program returns the same canonical family
for every rational table, including all valid source measurements. -/
theorem asp_modular_canonical_eq {k m : ℕ} (b : Fin m → Fin k → ℚ) :
    aspComputedModularCanonical b = aspComputedCanonicalBasis b := by
  let T := (aspComputedModularTriangle b).1
  let C := aspComputedModularCanonical b
  obtain ⟨hS, hdiag, hbelow⟩ := asp_modular_elimination_correct (aspRowModulus b)
    (asp_row_modulus_pos b) k (k+m) (aspComputedStabilizerGenerators b)
    (asp_computed_generators_contains_modulus b)
  change aspGeneratorLattice T = _ at hS
  change (∀ j, 0 < T j j ∧ T j j ∣ (aspRowModulus b : ℤ)) at hdiag
  change (∀ j i, j < i → T j i = 0) at hbelow
  obtain ⟨hD,hT,hU,hL⟩ :=
    asp_normalized_triangular_generators T (fun j => (hdiag j).1) hbelow
  change (∀ j, C j j = T j j) at hD
  change aspGeneratorLattice C = aspGeneratorLattice T at hL
  exact (asp_computed_canonical_basis_unique b C
    (fun j => (hD j).symm ▸ (hdiag j).1) hT hU
    (fun g => by
      rw [hL,hS]
      exact (asp_generator_lattice_iff _ _).trans (asp_computed_modular_rows_exact b g).symm)).symm

/-- Given a modulus of at most `2^n`, both the modular elimination
division count and the magnitude sizes of the actual final normalization
are bounded by explicit polynomials in the table dimensions and `n`.
The division count here is for the triangular passes. -/
theorem asp_modular_canonical_post_smith_budget {k m : ℕ} (b : Fin m → Fin k → ℚ)
    (n : ℕ) (hD : aspRowModulus b ≤ 2^n) :
    let R := aspComputedModularTriangle b
    let B := n+(n+2)*(k+m+k^2)+1
    R.2 ≤ k*(k+m+k^2)*(2*(n+1)+2) ∧
    ∀ j w, w ∈ aspUpperTrace R.1 j.val (R.1 j) → ∀ i,
      (w i).natAbs.size ≤ B+(B+1)*j.val+1 ∧
      ∀ z : ℤ, (w i / z).natAbs.size ≤ B+(B+1)*j.val+1 := by
  let R := aspComputedModularTriangle b
  let B := n+(n+2)*(k+m+k^2)+1
  obtain ⟨hwork, hsize⟩ := asp_modular_elimination_budget (aspRowModulus b) n
    (asp_row_modulus_pos b) hD k (k+m) (aspComputedStabilizerGenerators b)
  change ∀ j i, (R.1 j i).natAbs.size ≤ B at hsize
  have hval (j i) : (R.1 j i).natAbs ≤ 2^B := (Nat.size_le.mp (hsize j i)).le
  exact ⟨hwork, fun j w hw i => asp_upper_trace_bit_bound R.1 B j.val hval (R.1 j) (hval j) w hw i⟩

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
