/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Comparing rescaled derivatives at two different durations

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace Radial

open Set Filter MeasureTheory
open scoped Topology
variable {P Q R S U V W X Y Z F₁ F₂ G₁ G₂ : Matrix (Fin D) (Fin D) ℂ}
variable {p q w M d c b z ρ τ : ℝ}
variable {f g f₁ f₂ f₃ K K₁ K₂ : ℝ → Matrix (Fin D) (Fin D) ℂ}


/-- Difference of inverse durations in units of one segment. -/
def gain (x y : ℝ) := 1/x - 1/y

/-- Useful normalization for the derivative comparisons. -/
theorem gain_mul (hx : 0 < x) (hy : 0 < y) : gain x y * x * y = y-x := by
  unfold gain
  field_simp

/-- Strict positivity at two ordered positive durations. -/
theorem gain_pos (hx : 0 < x) (hxy : x < y) : 0 < gain x y :=
  sub_pos.mpr (one_div_lt_one_div_of_lt hx hxy)

/-- The linear terms at the two ends of the path supply a quantitative decrease. -/
theorem first_drop (hx : 0 < x) (hxy : x < y) (hr : 0 ≤ ρ)
    (hs : ρ*y ≤ 1/4) (hd : 0 ≤ d) (hp : 2/3*d ≤ p)
    (hq : q-p ≤ 5/4*d*(ρ*(y-x))) :
    d/3*gain x y ≤ p/x-q/y := by
  have hy := hx.trans hxy
  have hh : ρ*x ≤ 1/4 := (mul_le_mul_of_nonneg_left hxy.le hr).trans hs
  have ht : q-p ≤ (5/16*d)*gain x y*x := by
    rw [← gain_mul hx hy] at hq
    linarith only [hq,mul_le_mul_of_nonneg_right hh
      (show 0 ≤ d*gain x y*y by have := gain_pos hx hxy; positivity),
      mul_le_mul_of_nonneg_right hs (show 0 ≤ d*gain x y*x by have := gain_pos hx hxy; positivity)]
  have hn := gain_pos hx hxy
  have he : p/x-q/y = p*gain x y - (q-p)/y := by unfold gain; ring
  rw [he]
  have hi : q-p ≤ (5/16*d)*gain x y*y := ht.trans (by gcongr)
  linarith only [mul_le_mul_of_nonneg_right hp hn.le,(div_le_iff₀ hy).mpr hi,mul_nonneg hd hn.le]

/-- The quadratic integrand term is nonincreasing, even for nearby durations. -/
theorem square_drop (hx : 0 < x) (hxy : x < y) (hr : 0 ≤ ρ) (hs : ρ*y ≤ 1/4)
    (hd : 0 ≤ d) (hp : 2/3*d ≤ p) (hn : 0 ≤ q)
    (hq : q-p ≤ 5/4*d*(ρ*(y-x))) : q^2/y ≤ p^2/x := by
  have hy := hx.trans hxy
  have ht := sub_nonneg.mpr hxy.le
  have hh : ρ*x ≤ 1/4 := (mul_le_mul_of_nonneg_left hxy.le hr).trans hs
  have hb : q ≤ (1+2*ρ*(y-x))*p := by
    linarith only [hq,mul_le_mul_of_nonneg_right hp (mul_nonneg hr ht),
      mul_nonneg hd (mul_nonneg hr ht)]
  have he : x*(1+2*ρ*(y-x))^2 ≤ y := by
    have hv : 0 ≤ 1-4*ρ*x-4*ρ^2*x*(y-x) := by
      linarith only [hs,mul_le_mul_of_nonneg_right hh (mul_nonneg hr ht),mul_nonneg hr ht]
    linarith only [mul_nonneg ht hv]
  rw [div_le_div_iff₀ hy hx]
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg p),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hb 2) hx.le]

/-- The possible increase from the second derivative costs at most half the gain. -/
theorem second_rise (hx : 0 < x) (hxy : x < y) (hr : 0 ≤ ρ) (hs : ρ*y ≤ 1/4)
    (hd : 0 ≤ d) : 8*ρ*d*(ρ*(y-x)) ≤ d/2*gain x y := by
  have hy := hx.trans hxy
  have hh : ρ*x ≤ 1/4 := (mul_le_mul_of_nonneg_left hxy.le hr).trans hs
  have hz := mul_le_mul hh hs (mul_nonneg hr hy.le) (by norm_num)
  rw [← gain_mul hx hy]
  linarith only [mul_le_mul_of_nonneg_right hz (mul_nonneg hd (gain_pos hx hxy).le)]

end Radial

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
