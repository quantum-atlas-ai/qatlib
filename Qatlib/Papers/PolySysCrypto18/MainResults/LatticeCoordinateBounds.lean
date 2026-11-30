/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.PolySysCrypto18.MainResults.Sec8Lattice.SourceLattice
public import Mathlib.Data.Matrix.Mul

/-! # Lattice height bounds and the last Hermite pivot

For [PolySysCrypto18], Lemma 8.1 we compare a shortest nonzero vector in the
integer column span with a nonzero column, using the Euclidean norm and the
entrywise maximum of the basis. For [PolySysCrypto18], Lemma 8.2 we use the
strict ordering of the Hermite pivot rows and their positivity to isolate the
last coefficient and bound it by the vector's coordinate maximum. The latter
argument only needs the pivot and zero conditions, so it applies to an upper
echelon basis before reduction of the off-pivot entries. Construction of the
Hermite form and the change-of-basis estimates are outside this development.

[arXiv:1802.03856v2](https://arxiv.org/abs/1802.03856v2)
-/

set_option autoImplicit false

public section

namespace Qatlib.Papers.PolySysCrypto18.MainResults.LatticeCoordinateBounds

open Qatlib.Papers.PolySysCrypto18.MainResults
open Matrix

/-- Both bounds of [PolySysCrypto18], Lemma 8.1. A shortest nonzero vector in
the integer column span has Euclidean norm and absolute coordinates at most
`√m` times the entrywise maximum of the generating matrix. No independence
assumption is needed, since nonzeroness supplies a competing column. -/
theorem shortest_vector_euclidean_and_coordinate_bound {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℤ) (a : Fin n → ℤ) (ha : B *ᵥ a ≠ 0)
    (minimal : ∀ z : Fin n → ℤ, B *ᵥ z ≠ 0 →
      l2Norm (fun i => ((B *ᵥ a) i : ℝ)) ≤ l2Norm (fun i => ((B *ᵥ z) i : ℝ))) :
    l2Norm (fun i => ((B *ᵥ a) i : ℝ)) ≤ Real.sqrt (m : ℝ) * infNorm B ∧
      ∀ i, |((B *ᵥ a) i : ℝ)| ≤ Real.sqrt (m : ℝ) * infNorm B := by
  obtain ⟨i, j, hentry⟩ : ∃ i j, B i j ≠ 0 := by
    by_contra! h
    apply ha
    funext k
    simp [Matrix.mulVec_apply_eq_sum, h]
  have hcol : B *ᵥ Pi.single j 1 ≠ 0 := by
    rw [Matrix.mulVec_single_one]
    exact fun h => hentry (congrFun h i)
  have hheight (k : Fin m) : |(B k j : ℝ)| ≤ (infNorm B : ℝ) := by
    have hn : (B k j).natAbs ≤ infNorm B := by
      exact Finset.le_sup_of_le (Finset.mem_univ k)
        (Finset.le_sup (f := fun l => (B k l).natAbs) (Finset.mem_univ j))
    have hz : |B k j| ≤ (infNorm B : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hn
    exact_mod_cast hz
  have hnorm : l2Norm (fun k => ((B *ᵥ a) k : ℝ)) ≤ Real.sqrt (m : ℝ) * infNorm B := by
    refine (minimal _ hcol).trans ?_
    rw [Matrix.mulVec_single_one]
    exact Sec8Lattice.lemma_8_1 _ _ (Nat.cast_nonneg _) hheight
  refine ⟨hnorm, fun k => le_trans ?_ hnorm⟩
  unfold l2Norm sqNorm
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (fun i _ => sq_nonneg ((B *ᵥ a) i : ℝ)) (Finset.mem_univ k))

/-- Under the column Hermite pivot conditions, the final pivot coordinate of
`H *ᵥ c` equals the final coefficient times its positive pivot. Consequently
the last coefficient is bounded by the maximum absolute coordinate of `H *ᵥ c`,
as in [PolySysCrypto18], Lemma 8.2. -/
theorem last_hermite_coefficient_bound {m n : ℕ} (H : Matrix (Fin m) (Fin (n + 1)) ℤ)
    (pivot : Fin (n + 1) → Fin m) (hmono : StrictMono pivot)
    (hpivot : 1 ≤ H (pivot (Fin.last n)) (Fin.last n))
    (hzero : ∀ i j, pivot j < i → H i j = 0) (c : Fin (n + 1) → ℤ) :
    (H *ᵥ c) (pivot (Fin.last n)) = H (pivot (Fin.last n)) (Fin.last n) * c (Fin.last n) ∧
      (c (Fin.last n)).natAbs ≤ Finset.univ.sup fun i => ((H *ᵥ c) i).natAbs := by
  have heq : (H *ᵥ c) (pivot (Fin.last n)) =
      H (pivot (Fin.last n)) (Fin.last n) * c (Fin.last n) := by
    rw [Matrix.mulVec_apply_eq_sum]
    refine Finset.sum_eq_single (Fin.last n) (fun j _ hj => ?_) (by simp)
    rw [hzero _ _ (hmono (lt_of_le_of_ne (Fin.le_last j) hj)), zero_mul]
  refine ⟨heq, le_trans ?_ (Finset.le_sup (Finset.mem_univ (pivot (Fin.last n))))⟩
  rw [heq, Int.natAbs_mul]
  have hp : 1 ≤ (H (pivot (Fin.last n)) (Fin.last n)).natAbs := by
    exact Int.natAbs_pos.mpr (by omega)
  simpa using Nat.mul_le_mul_right (c (Fin.last n)).natAbs hp

end Qatlib.Papers.PolySysCrypto18.MainResults.LatticeCoordinateBounds
