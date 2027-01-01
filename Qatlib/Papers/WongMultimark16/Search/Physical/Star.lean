/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.RateError
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two leading marked blocks of Appendices A.3 to A.5

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {m k p : ℕ} {a b d t x g w γ u v : ℝ}


namespace Leading

/-- Dimensionless rate g=Mγ and off-diagonal magnitude w=γ√M. -/
def triple (g w : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1,-w,0; -w,-g,-w; 0,-w,0]

/-- The additional unmarked leaf in the a,b,i,j block of Appendix A.4. -/
def four (g w : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1,-w,0,0; -w,-g,-w,-w; 0,-w,0,0; 0,-w,0,0]

/-- Common cubic, with the zero mode removed when there are four coordinates. -/
def cubic (d g b t : ℝ) :=
  t^3+(1+g)*t^2+(g-(d-1)*b)*t-(d-2)*b

/-- The characteristic determinant in the three-color marked block. -/
theorem triple_det (g w t : ℝ) :
    (triple g w - t • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = -cubic 3 g (w^2) t := by
  rw [Matrix.det_fin_three]
  simp [triple,Matrix.smul_apply,cubic]
  ring

/-- The two equal leaves contribute the zero root of the quartic. -/
theorem four_det (g w t : ℝ) :
    (four g w - t • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det = t*cubic 4 g (w^2) t := by
  have he : four g w - t • (1 : Matrix (Fin 4) (Fin 4) ℝ) =
      !![-1-t,-w,0,0; -w,-g-t,-w,-w; 0,-w,-t,0; 0,-w,0,-t] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [four,Matrix.smul_apply]
  rw [he,Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,cubic]
  ring_nf
  erw [show (1:Fin 4).succAbove (2:Fin 3) = 3 by decide]
  simp
  ring

/-- The exact signs in the displayed equation for a,b,i. -/
theorem appendix_three (x γ t : ℝ) (hx : 0 ≤ x) :
    (triple (γ*x) (γ*Real.sqrt x) - t • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det =
      -t^3-(γ*x+1)*t^2+γ*x*(2*γ-1)*t+γ^2*x := by
  rw [triple_det,cubic,mul_pow,Real.sq_sqrt hx]
  ring

/-- The exact quartic in the stated M,γ coordinates. -/
theorem appendix_four (x γ t : ℝ) (hx : 0 ≤ x) :
    (four (γ*x) (γ*Real.sqrt x) - t • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det =
      t^4+(1+x*γ)*t^3+x*γ*(1-3*γ)*t^2-2*x*γ^2*t := by
  rw [four_det,cubic,mul_pow,Real.sq_sqrt hx]
  ring

end Leading

end Qatlib.Papers.WongMultimark16.Search.Physical
