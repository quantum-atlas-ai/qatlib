/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Projected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two projected directions as approximate eigenvectors

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix ScalarModels

namespace Cells

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k l m : ℕ} {γ : ℝ}

/-- The two signed directions in the paper before multiplication by
the common inverse square root of two. -/
def pair (k l m : ℕ) (s : ℝ) := restAxis + s • axis k l m

/-- The corresponding energy of the compressed problem. -/
def level (n k l m : ℕ) (s : ℝ) :=
  -gammaC2 k n m*k - s * splitting n k l m

/-- The two directions each have squared norm two. -/
theorem pair_norm (hk : 0 < k) (l m : ℕ) {s : ℝ} (hs : s^2 = 1) :
    pair k l m s ⬝ᵥ pair k l m s = 2 := by
  obtain ⟨he,hr,hu⟩ := orthonormal hk l m
  have he' : axis k l m ⬝ᵥ restAxis = 0 := (dotProduct_comm _ _).trans he
  rw [pair,add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_smul,
    smul_dotProduct,smul_dotProduct,dotProduct_smul,he,he',hr,hu]
  simp only [smul_eq_mul]
  nlinarith

/-- Each direction solves the two-cell eigenproblem. -/
theorem pair_eigen (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) {s : ℝ} (hs : s^2 = 1) :
    compression n k l m *ᵥ ![1,s] = level n k l m s • ![1,s] := by
  rw [compressed h hk hb hm]
  funext i
  fin_cases i <;> simp [level,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · ring
  linear_combination splitting n k l m * hs

/-- Decomposition of the marked coordinate in the rotated plane and
its orthogonal complement. -/
theorem resolve_mark (hk : 0 < k) (l m : ℕ) :
    (![1,0,0] : Fin 3 → ℝ) =
      axis k l m 0 • axis k l m + coefficient k l m • outside k l m := by
  have he := (orthonormal hk l m).2.2
  simp [axis,dotProduct,Fin.sum_univ_three] at he
  funext i
  fin_cases i <;> simp [axis,outside]
  · linarith only [he]
  ring

/-- Exact residual. Both signed vectors have an error along the same
unit direction, independent of the sign. -/
theorem pair_residual (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) {s : ℝ} (hs : s^2 = 1) :
    model n k l m (gammaC2 k n m) *ᵥ pair k l m s -
      level n k l m s • pair k l m s =
        -(strength n k m * coefficient k l m) • outside k l m := by
  rw [pair,mulVec_add,mulVec_smul,move_rest,move_axis h hk hb hm,resolve_mark hk l m,
    level,splitting]
  have identity (a b : ℝ) : s*(s*(a*b)) = a*b := by
    linear_combination a*b*hs
  have hq : s*(s*(strength n k m*axis k l m 0)) = strength n k m*axis k l m 0 :=
    identity _ _
  have he : (s*(s*(strength n k m*axis k l m 0))) • axis k l m =
      (strength n k m*axis k l m 0) • axis k l m := by rw [hq]
  calc
    _ = -(strength n k m*coefficient k l m) • outside k l m +
        ((s*(s*(strength n k m*axis k l m 0))) • axis k l m -
        (strength n k m*axis k l m 0) • axis k l m) := by module
    _ = _ := by rw [he,sub_self,add_zero]

end Cells

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
