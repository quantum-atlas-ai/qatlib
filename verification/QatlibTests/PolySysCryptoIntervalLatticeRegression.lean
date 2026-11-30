/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.PolySysCrypto18.MainResults.DyadicOptimization
import Qatlib.Papers.PolySysCrypto18.MainResults.LatticeCoordinateBounds
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! # Consumer checks for dyadic optimization and lattice bounds

The examples use a nonzero binary offset, feasible and empty intervals, a
rank-one lattice with two nonzero coordinates, and a two-pivot Hermite matrix.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.PolySysCryptoIntervalLatticeRegression

open Qatlib.Papers.PolySysCrypto18.MainResults
open Qatlib.Papers.PolySysCrypto18.MainResults.DyadicOptimization
open Qatlib.Papers.PolySysCrypto18.MainResults.LatticeCoordinateBounds
open Matrix

example : ∃ bits : Fin 3 → Bool, -3 + binaryOffset bits - 2 = 0 :=
  (mem_dyadic_interval_iff_exists_bits 2 (-3) 3).mp (by norm_num)

example : ¬ ∃ bits : Fin 3 → Bool, -3 + binaryOffset bits - 5 = 0 := by
  rw [← mem_dyadic_interval_iff_exists_bits]
  norm_num

example : ∃ (w : Fin 2 → Bool) (bits : Fin 2 → Bool),
    (w 0).toNat + (w 1).toNat = 1 ∧
      (2 : ℤ) + binaryOffset bits - (3 * ((w 1).toNat : ℤ) + 2) = 0 := by
  let constraint : Fin 1 → (Fin 2 → Bool) → ℤ := fun _ w =>
    ((w 0).toNat : ℤ) + (w 1).toNat - 1
  let obj : (Fin 2 → Bool) → ℤ := fun w => 3 * ((w 1).toNat : ℤ) + 2
  obtain ⟨w, bits, hw, hbits⟩ :=
    (exists_feasible_in_dyadic_interval_iff_exists_extended_solution constraint obj 2 2).mp
      ⟨![false, true], by decide, by decide, by decide⟩
  refine ⟨w, bits, ?_, hbits⟩
  have h := hw 0
  change (↑(w 0).toNat : ℤ) + (w 1).toNat - 1 = 0 at h
  omega

/-- An exact interval oracle for the two feasible objective values 5 and 2.
It gives priority to 5 whenever both values are in the queried interval. -/
private def twoPointOracle (lo : ℤ) (β : ℕ) : Option ℤ :=
  if lo ≤ 5 ∧ 5 < lo + 2 ^ β then some 5
  else if lo ≤ 2 ∧ 2 < lo + 2 ^ β then some 2 else none

/-- The test oracle answers every interval query for its two feasible values. -/
private theorem two_point_oracle_correct (lo : ℤ) (β : ℕ) :
    (twoPointOracle lo β).elim
      (¬ ∃ x : ℤ, (x = 5 ∨ x = 2) ∧ lo ≤ x ∧ x < lo + 2 ^ β)
      (fun x => (x = 5 ∨ x = 2) ∧ lo ≤ x ∧ x < lo + 2 ^ β) := by
  by_cases h₅ : lo ≤ 5 ∧ 5 < lo + 2 ^ β
  · rw [twoPointOracle, ite_eq_left h₅]
    exact ⟨Or.inl rfl, h₅⟩
  · by_cases h₂ : lo ≤ 2 ∧ 2 < lo + 2 ^ β
    · rw [twoPointOracle, ite_eq_right h₅, ite_eq_left h₂]
      exact ⟨Or.inr rfl, h₂⟩
    · rw [twoPointOracle, ite_eq_right h₅, ite_eq_right h₂]
      rintro ⟨_, rfl | rfl, h⟩
      · exact h₅ h
      · exact h₂ h

example : IsIntervalMinimum (fun x : ℤ => x = 5 ∨ x = 2) (fun x => x) 0 8 (some 2) ∧
    (dyadicMin twoPointOracle 0 3).2 = 4 := by
  have h := dyadic_min_correct (fun x : ℤ => x = 5 ∨ x = 2) (fun x => x)
    twoPointOracle two_point_oracle_correct 0 3
  have hresult : (dyadicMin twoPointOracle 0 3).1 = some 2 := by decide
  rw [hresult] at h
  exact h

example : (¬ ∃ x : ℤ, (x = 5 ∨ x = 2) ∧ 8 ≤ x ∧ x < 12) ∧
    (dyadicMin twoPointOracle 8 2).2 = 3 := by
  have h := dyadic_min_correct (fun x : ℤ => x = 5 ∨ x = 2) (fun x => x)
    twoPointOracle two_point_oracle_correct 8 2
  have hresult : (dyadicMin twoPointOracle 8 2).1 = none := by decide
  rw [hresult] at h
  exact h

/-- The column `(3, -4)` generates a rank-one lattice in dimension two. -/
private def lineBasis : Matrix (Fin 2) (Fin 1) ℤ := !![3; -4]

example : l2Norm (fun i => (lineBasis i 0 : ℝ)) ≤ Real.sqrt 2 * infNorm lineBasis ∧
    ∀ i, |(lineBasis i 0 : ℝ)| ≤ Real.sqrt 2 * infNorm lineBasis := by
  have hnonzero : lineBasis *ᵥ (fun _ => 1) ≠ 0 := by
    intro h
    have hfirst := congrFun h 0
    norm_num [mulVec_apply_eq_sum, lineBasis, Fin.sum_univ_one] at hfirst
  have hminimal (z : Fin 1 → ℤ) (hz : lineBasis *ᵥ z ≠ 0) :
      l2Norm (fun i => ((lineBasis *ᵥ (fun _ => 1)) i : ℝ)) ≤
        l2Norm (fun i => ((lineBasis *ᵥ z) i : ℝ)) := by
    have hz₀ : z 0 ≠ 0 := by
      intro h
      apply hz
      funext i
      simp [mulVec_apply_eq_sum, h]
    have hnat : 1 ≤ (z 0).natAbs := Int.natAbs_pos.mpr hz₀
    have habs : (1 : ℝ) ≤ |(z 0 : ℝ)| := by
      have hint : (1 : ℤ) ≤ |z 0| := by rw [← Int.natCast_natAbs]; exact_mod_cast hnat
      exact_mod_cast hint
    have hsq : (1 : ℝ) ≤ (z 0 : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact one_le_pow₀ habs
    apply Real.sqrt_le_sqrt
    norm_num [sqNorm, mulVec_apply_eq_sum, lineBasis, Fin.sum_univ_one,
      Fin.sum_univ_two]
    nlinarith
  simpa [mulVec_apply_eq_sum, Fin.sum_univ_one] using
    shortest_vector_euclidean_and_coordinate_bound lineBasis (fun _ => 1) hnonzero hminimal

example : let H : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 0, 3]
    (H *ᵥ ![2, -2]) 1 = -6 ∧ 2 ≤ Finset.univ.sup fun i => ((H *ᵥ ![2, -2]) i).natAbs := by
  let H : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 0, 3]
  have hpivot : 1 ≤ H 1 1 := by decide
  have hzero : ∀ i j : Fin 2, j < i → H i j = 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  exact last_hermite_coefficient_bound H id strictMono_id hpivot hzero ![2, -2]

#print axioms mem_dyadic_interval_iff_exists_bits
#print axioms exists_feasible_in_dyadic_interval_iff_exists_extended_solution
#print axioms dyadic_min_correct
#print axioms shortest_vector_euclidean_and_coordinate_bound
#print axioms last_hermite_coefficient_bound

end QatlibTests.PolySysCryptoIntervalLatticeRegression
