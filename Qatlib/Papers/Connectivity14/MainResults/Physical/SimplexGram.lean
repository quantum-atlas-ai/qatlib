/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexVectors
public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexWeights
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Weighted orthogonality of the seven displayed eigenvectors

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

namespace Simplex

variable {i j l o p q : Label m} {u v w z : Vertex m}

/-- Squared weighted lengths, in a form exposing nonvanishing. -/
def lengths (z : ℂ) : Fin 7 → ℂ :=
  ![z*(z+1), 2*z*(z-1)*(z+1), 2*z*(z-1)^2,
    2*z*(z-2)*(z-1)^2, 2*z, 2*z*(z-1)*(z+1), 2*(z-1)*(z+1)]

/-- Pull the counting measure back from the full graph. -/
def mass (z : ℂ) : Fin 7 → ℂ :=
  ![1,z-1,1,z-1,z-1,z-1,(z-1)*(z-2)]

/-- These are the actual sizes of the seven classes. -/
theorem mass_eq (m : ℕ) (k : Fin 7) : mass m k = (sizes m k:ℂ) := by
  fin_cases k <;> simp [mass,sizes]

/-- The transpose weighted by the class sizes is an orthogonal dual.
All entries are polynomial identities. -/
theorem gram (z : ℂ) :
    ((modes z)ᵀ * diagonal (mass z)) * modes z = diagonal (lengths z) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [mul_diagonal,transpose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [modes,mass,lengths,Fin.sum_univ_succ] <;> ring

/-- The seven squared lengths are nonzero whenever all classes exist. -/
theorem nonzero (hm : 3 ≤ m) (i : Fin 7) : lengths m i ≠ 0 := by
  have h₀ : (m:ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have h₁ : (m:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show m ≠ 1 by omega))
  have h₂ : (m:ℂ)-2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show m ≠ 2 by omega))
  have h₃ : (m:ℂ)+1 ≠ 0 := by exact_mod_cast (show m+1 ≠ 0 by omega)
  fin_cases i <;> simp [lengths,h₀,h₁,h₂,h₃]

/-- The explicit eigenvectors form a basis at every allowed order. -/
theorem independent (hm : 3 ≤ m) : IsUnit (modes m).det := by
  have he := congrArg Matrix.det (gram m)
  rw [Matrix.det_mul,det_diagonal] at he
  have hn : (∏ k, lengths m k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => nonzero hm k
  rw [← he] at hn
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hn)

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
