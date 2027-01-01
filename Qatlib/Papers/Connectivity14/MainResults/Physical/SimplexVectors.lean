/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexQuotient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Seven explicit modes for the simplex quotient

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

/-- Eigenvalues in the order used in the supplemental material. -/
def list (z : ℂ) : Fin 7 → ℂ := ![0,1,1,z,z+1,z+1,z+2]

/-- Right eigenvectors in the unnormalized class coordinates, as columns.
The repeated eigenvalues each have an even and an odd mode under
interchange of the two labels of the marked edge. -/
def modes (z : ℂ) : Matrix (Fin 7) (Fin 7) ℂ :=
  !![1,1-z,1-z,(z-2)*(z-1),1,1-z,1-z;
     1,-z,2-z,2-z,0,2,1;
     1,z-1,1-z,(z-2)*(z-1),-1,1-z,z-1;
     1,z,2-z,2-z,0,2,-1;
     1,-1,1,2-z,-1,1-z,-1;
     1,1,1,2-z,1,1-z,1;
     1,0,2,2,0,2,0]

/-- Exact eigenvector identity before the square-root normalization. -/
theorem modes_eq (m : ℕ) :
    quotient m * modes m = modes m * diagonal (list m) := by
  ext i j
  rw [mul_diagonal]
  change (quotient m *ᵥ fun k => modes m k j) i = _
  rw [result_eq]
  fin_cases i <;> fin_cases j <;> simp [result,modes,list] <;> ring

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
