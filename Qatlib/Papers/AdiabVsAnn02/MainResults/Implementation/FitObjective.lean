/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitLogs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Equal-weight least squares for the logarithm of the physical gap

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Finset Real
variable {n m i j k q : ℕ} {a b c d s t x y z u v r p h l g ε δ : ℝ}

namespace TripleFit

variable {N H M J B L U : ℕ} {ξ η : ℝ}

/-- Squared residuals of the specified log-linear model. The fitted
intercept is log A. Each listed size has weight one. -/
def loss (q : ℕ) (a p c : ℝ) : List ℕ → ℝ
  | [] => 0
  | n::ns => (log (symGap q n)-a-p*log n+c*n)^2+loss q a p c ns

/-- Center the log-size column near the mean of the displayed sizes. -/
def shift : ℤ := 4370000000000000

/-- First predictor. -/
def predictor (n : ℕ) := (precision:ℝ)*log n-shift

/-- Taking the log-size component out of the negative size column
improves the numerical bounds without changing its fitted coefficient. -/
def residualSize (n : ℕ) := 79*predictor n+(80-(n:ℝ))*precision

/-- Scaled response. -/
def response (q n : ℕ) := (precision:ℝ)*log (symGap q n)

/-- Sufficient statistics for all differences of quadratic losses. -/
structure Moments where
  /-- Number of observations. -/
  count : ℝ
  /-- Sum of first predictors. -/
  x : ℝ
  /-- Sum of second predictors. -/
  z : ℝ
  /-- Sum of responses. -/
  y : ℝ
  /-- First predictor sum of squares. -/
  xx : ℝ
  /-- Cross product of predictors. -/
  xz : ℝ
  /-- Second predictor sum of squares. -/
  zz : ℝ
  /-- Cross product of first predictor and response. -/
  xy : ℝ
  /-- Cross product of second predictor and response. -/
  zy : ℝ

/-- Incorporate one observation. -/
def Moments.add (m : Moments) (x z y : ℝ) : Moments :=
  ⟨1+m.count,x+m.x,z+m.z,y+m.y,x*x+m.xx,x*z+m.xz,z*z+m.zz,x*y+m.xy,z*y+m.zy⟩

/-- Physical moments on precisely the given list of sizes. -/
def moments (q : ℕ) : List ℕ → Moments
  | [] => ⟨0,0,0,0,0,0,0,0,0⟩
  | n::ns => (moments q ns).add (predictor n) (residualSize n) (response q n)

/-- Quadratic part, dropping the constant term for the zero prediction. -/
def Moments.poly (m : Moments) (a p c : ℝ) :=
  m.count*a^2+m.xx*p^2+m.zz*c^2+2*(m.x*a*p+m.z*a*c+m.xz*p*c)-
    2*(m.y*a+m.xy*p+m.zy*c)

/-- Intercept after the invertible column operations. -/
def intercept (a p c : ℝ) := (precision:ℝ)*a+shift*p-80*precision*c

/-- First slope after removing a multiple of the log-size column. -/
def slope (p c : ℝ) := p-79*c

/-- The two parameterizations are related by a positive scaling of
objective differences. -/
theorem loss_difference (q : ℕ) (a p c : ℝ) (ns : List ℕ) :
    (precision:ℝ)^2*(loss q a p c ns-loss q 0 0 0 ns) =
      (moments q ns).poly (intercept a p c) (slope p c) c := by
  induction ns with
  | nil => simp [loss,moments,Moments.poly]
  | cons n ns ih =>
    have he : (precision:ℝ)*(log (symGap q n)-a-p*log n+c*n) =
        response q n-intercept a p c-slope p c*predictor n-c*residualSize n := by
      unfold response intercept slope residualSize predictor
      ring
    rw [loss,loss,add_sub_add_comm,mul_add,ih,mul_sub,← mul_pow,he]
    simp only [moments,Moments.add,Moments.poly,sub_zero,zero_mul,add_zero]
    unfold response
    ring

end TripleFit

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
