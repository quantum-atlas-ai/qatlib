/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Tensor product of the same orthogonal change on all ordinary bits
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Annealing WeightSector Finset Matrix Real

variable {n : ℕ} {d s : ℝ}

/-- Matrix of the common local change of coordinates in the string basis. -/
def cube (p : ℝ) (n : ℕ) : Matrix (Bits n) (Bits n) ℝ :=
  Matrix.of fun z y => ∏ i, localU p (z i) (y i)

/-- The tensor product is still symmetric. -/
theorem cube_symm (p : ℝ) (n : ℕ) : (cube p n)ᵀ = cube p n := by
  ext z y
  simp only [transpose_apply,cube,Matrix.of_apply]
  exact prod_congr rfl fun _ _ => local_symm _ _ _

/-- Orthogonality without a permutation-invariance assumption on inputs. -/
theorem cube_sq {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    cube p n*cube p n = 1 := by
  ext z y
  simp only [mul_apply,cube,Matrix.of_apply,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i : Fin n => fun b => localU p (z i) b*localU p b (y i))]
  simp only [local_product hp,Matrix.one_apply]
  by_cases h : z=y
  · subst y
    simp
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

/-- A second use of the same matrix reverses the change. -/
theorem cube_twice {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (v : Bits n → ℝ) :
    cube p n *ᵥ (cube p n *ᵥ v) = v := by
  rw [mulVec_mulVec,cube_sq hp,one_mulVec]

/-- Euclidean inner products in the string basis are preserved. -/
theorem cube_dot {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (u v : Bits n → ℝ) :
    (cube p n *ᵥ u) ⬝ᵥ (cube p n *ᵥ v) = u ⬝ᵥ v := by
  rw [dotProduct_mulVec,← mulVec_transpose,cube_symm,cube_twice hp]

/-- The product kernel commutes with every relabeling of ordinary bits. -/
theorem cube_perm (p : ℝ) (z y : Bits n) (σ : Equiv.Perm (Fin n)) :
    cube p n (z ∘ σ) (y ∘ σ) = cube p n z y :=
  Equiv.prod_comp σ (fun i => localU p (z i) (y i))

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
