/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The printed normalized seven-by-seven matrix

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

/-- Matrix in the supplement with x=√(M−1) and y=√(M−2). -/
def printed (m : ℕ) (x y : ℂ) : Matrix (Fin 7) (Fin 7) ℂ :=
  !![m,-x,-1,0,0,0,0;
     -x,2,0,0,-1,0,0;
     -1,0,m,-x,0,0,0;
     0,0,-x,2,0,-1,0;
     0,-1,0,0,m,-1,-y;
     0,0,0,-1,-1,m,-y;
     0,0,0,0,-y,-y,2]

/-- Square roots of the seven cell cardinalities. -/
def spread (x y : ℂ) : Fin 7 → ℂ := ![1,x,1,x,x,x,x*y]

/-- The two square-root parameters give the matrix change of basis. -/
theorem rescaled (m : ℕ) (x y : ℂ) (hx : x^2 = (m:ℂ)-1) (hy : y^2 = (m:ℂ)-2) :
    printed m x y * diagonal (spread x y) = diagonal (spread x y) * quotient m := by
  ext i j
  rw [mul_diagonal,diagonal_mul]
  have h₁ : 1-(m:ℂ) = -x^2 := by rw [hx]; ring
  have h₂ : 2-(m:ℂ) = -y^2 := by rw [hy]; ring
  fin_cases i <;> fin_cases j <;> simp [printed,spread,quotient,h₁,h₂] <;> ring

/-- The physical restriction agrees with the displayed seven-dimensional
matrix at the stated normalizations. -/
theorem exact_matrix (hm : 3 ≤ m) :
    seven m = printed m (Real.sqrt ((m:ℝ)-1)) (Real.sqrt ((m:ℝ)-2)) := by
  have hn : 3 ≤ (m:ℝ) := by exact_mod_cast hm
  have h₁ : 0 ≤ (m:ℝ)-1 := by linarith
  have h₂ : 0 ≤ (m:ℝ)-2 := by linarith
  have hx : (Real.sqrt ((m:ℝ)-1):ℂ)^2 = (m:ℂ)-1 := by
    exact_mod_cast Real.sq_sqrt h₁
  have hy : (Real.sqrt ((m:ℝ)-2):ℂ)^2 = (m:ℂ)-2 := by
    exact_mod_cast Real.sq_sqrt h₂
  have hc : change m =
      diagonal (spread (Real.sqrt ((m:ℝ)-1)) (Real.sqrt ((m:ℝ)-2))) := by
    rw [change]
    congr 1
    funext k
    fin_cases k <;> simp [sizes,spread,Real.sqrt_mul h₁]
  have hi : change m * unscale m = 1 := by
    rw [change,unscale,diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext k
    have hp := sizes_pos hm k
    exact mul_inv_cancel₀ (by positivity)
  have he := rescaled m _ _ hx hy
  rw [← hc] at he
  rw [seven,← he,Matrix.mul_assoc,hi,Matrix.mul_one]

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
