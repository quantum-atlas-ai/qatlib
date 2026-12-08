/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspTriangularElimination
public import Mathlib.Data.Nat.Size

@[expose] public section

/-!
# Modular representatives for integer generator elimination

[Kitaev1995], Sections 1 and 4. When an integer lattice contains
all modulus multiples, reduce every generator coordinate modulo
the modulus and retain the modulus times the coordinate basis.
This preserves the lattice with entry sizes capped before each
Euclidean pass.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped BigOperators

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Separate the residue representatives from the modulus times
the coordinate generators. -/
def aspResidueGenerators {t d : ℕ} (D : ℕ) (A : Matrix (Fin t) (Fin d) ℤ) :
    Matrix (Fin (t+d)) (Fin d) ℤ :=
  fun j => Sum.elim
    (fun r i => A r i % (D : ℤ))
    (fun i => (D : ℤ) • (Pi.single i 1 : AspLattice d))
    (finSumFinEquiv.symm j)

/-- A row in the ordinary-input block consists of its nonnegative residues. -/
theorem asp_residue_generators_input {t d : ℕ} (D : ℕ) (A : Matrix (Fin t) (Fin d) ℤ)
    (r : Fin t) :
    aspResidueGenerators D A (finSumFinEquiv (.inl r)) = fun i => A r i % (D : ℤ) := by
  simp [aspResidueGenerators]

/-- A row in the additional block is the modulus times a coordinate vector. -/
theorem asp_residue_generators_modulus {t d : ℕ} (D : ℕ) (A : Matrix (Fin t) (Fin d) ℤ)
    (i : Fin d) :
    aspResidueGenerators D A (finSumFinEquiv (.inr i)) = (D : ℤ) • (Pi.single i 1 : AspLattice d) := by
  simp [aspResidueGenerators]

/-- The coordinate-generator block contains every modulus multiple. -/
theorem asp_residue_generators_contains_modulus {t d : ℕ} (D : ℕ) (A : Matrix (Fin t) (Fin d) ℤ)
    (v : AspLattice d) :
    (D : ℤ) • v ∈ aspGeneratorLattice (aspResidueGenerators D A) := by
  let B := aspResidueGenerators D A
  let S := aspGeneratorLattice B
  have hmem (i : Fin d) : (D : ℤ) • (Pi.single i 1 : AspLattice d) ∈ S := by
    rw [← asp_residue_generators_modulus D A i]
    exact AddSubgroup.subset_closure ⟨finSumFinEquiv (.inr i),rfl⟩
  have he : (∑ i : Fin d, v i • ((D : ℤ) • (Pi.single i 1 : AspLattice d))) = (D : ℤ) • v := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, Int.zsmul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro i _ hij
      simp [Ne.symm hij]
    · simp
  rw [← he]
  exact S.sum_mem (fun i _ => S.zsmul_mem (hmem i) _)

/-- Reducing the ordinary coordinates modulo the supplied modulus
and including the modulus block preserves the generated lattice. -/
theorem asp_residue_generators_lattice {t d : ℕ} (D : ℕ) (A : Matrix (Fin t) (Fin d) ℤ)
    (hD : ∀ v : AspLattice d, (D : ℤ) • v ∈ aspGeneratorLattice A) :
    aspGeneratorLattice (aspResidueGenerators D A) = aspGeneratorLattice A := by
  let B := aspResidueGenerators D A
  let S := aspGeneratorLattice A
  let T := aspGeneratorLattice B
  have hA (j : Fin t) : A j ∈ S := AddSubgroup.subset_closure ⟨j,rfl⟩
  have hB (j : Fin (t+d)) : B j ∈ T := AddSubgroup.subset_closure ⟨j,rfl⟩
  let q := fun (j : Fin t) (i : Fin d) => A j i / (D : ℤ)
  have he (j : Fin t) : B (finSumFinEquiv (Sum.inl j)) + (D : ℤ) • q j = A j := by
    change aspResidueGenerators D A (finSumFinEquiv (Sum.inl j)) + (D : ℤ) • q j = _
    rw [asp_residue_generators_input]
    funext i
    exact Int.emod_add_mul_ediv (A j i) (D : ℤ)
  apply le_antisymm
  · apply (AddSubgroup.closure_le S).mpr
    rintro _ ⟨j,rfl⟩
    obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective j
    cases u with
    | inl j =>
      have hb : B (finSumFinEquiv (Sum.inl j)) = A j - (D : ℤ) • q j := eq_sub_of_add_eq (he j)
      change B (finSumFinEquiv (Sum.inl j)) ∈ S
      rw [hb]
      exact S.sub_mem (hA j) (hD (q j))
    | inr j =>
      rw [asp_residue_generators_modulus]
      exact hD _
  · apply (AddSubgroup.closure_le T).mpr
    rintro _ ⟨j,rfl⟩
    rw [← he j]
    exact T.add_mem (hB _) (asp_residue_generators_contains_modulus D A (q j))

/-- Before the next Euclidean pass, every integer entry has absolute
value at most the modulus, independent of its original magnitude. -/
theorem asp_residue_generators_entry_bound {t d : ℕ} (D : ℕ) (hD : 0 < D)
    (A : Matrix (Fin t) (Fin d) ℤ) (j : Fin (t+d)) (i : Fin d) :
    (aspResidueGenerators D A j i).natAbs ≤ D := by
  obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective j
  have hd : (0 : ℤ) < D := by exact_mod_cast hD
  cases u with
  | inl j =>
    rw [asp_residue_generators_input]
    have hn := Int.natAbs_of_nonneg (Int.emod_nonneg (A j i) hd.ne')
    exact_mod_cast (show (↑((A j i % (D : ℤ)).natAbs) : ℤ) ≤ D from
      hn ▸ (Int.emod_lt_of_pos (A j i) hd).le)
  | inr j =>
    rw [asp_residue_generators_modulus]
    by_cases hi : i = j
    · subst i
      simp
    · simp [hi]

/-- For a modulus at most `2^n` the next pass can use one sign bit
and at most `n+1` magnitude bits per input entry. -/
theorem asp_residue_generators_bit_bound {t d : ℕ} (D n : ℕ) (hD : 0 < D) (h : D ≤ 2^n)
    (A : Matrix (Fin t) (Fin d) ℤ) (j : Fin (t+d)) (i : Fin d) :
    (aspResidueGenerators D A j i).natAbs.size ≤ n+1 := by
  apply Nat.size_le.mpr
  apply ((asp_residue_generators_entry_bound D hD A j i).trans h).trans_lt
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
