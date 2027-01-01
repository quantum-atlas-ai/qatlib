/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitDisplay
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The regression problem obtained by reading the printed ordinates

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

namespace Display

open Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric.NumericTriple (diamonds ordinate)

/-- A fixed multiplicative factor clears the axis denominator without
rounding any of the observations. -/
def source (i : ℕ) := (vertical i:ℝ)*log 10

/-- Actual squared residuals from the visible ordinates converted to
natural logarithms. The size labels are the integer numbers of bits. -/
def chartLoss (a p c : ℝ) : List (ℕ × ℕ × ℕ) → ℝ
  | [] => 0
  | (n,_,i)::ps => (ordinate i*log 10-a-p*log n+c*n)^2+chartLoss a p c ps

private def cleared (a p c : ℝ) : List (ℕ × ℕ × ℕ) → ℝ
  | [] => 0
  | (n,_,i)::ps => (source i-a-p*log n+c*n)^2+cleared a p c ps

private theorem conversion (a p c : ℝ) (ps : List (ℕ × ℕ × ℕ)) :
    cleared a p c ps = 440102^2*chartLoss (a/440102) (p/440102) (c/440102) ps := by
  induction ps with
  | nil => simp [cleared,chartLoss]
  | cons z ps ih =>
    rcases z with ⟨n,j,i⟩
    rw [cleared,chartLoss,ih,ordinate_eq,source]
    ring

/-- Sums over the axis coordinates with denominators cleared. -/
def plotted : List (ℕ × ℕ × ℕ) → Moments
  | [] => ⟨0,0,0,0,0,0,0,0,0⟩
  | (n,_,i)::ps => (plotted ps).add (predictor n) (residualSize n) (precision*source i)

private theorem reduction (a p c : ℝ) (ps : List (ℕ × ℕ × ℕ)) :
    (precision:ℝ)^2*(cleared a p c ps-cleared 0 0 0 ps) =
      (plotted ps).poly (intercept a p c) (slope p c) c := by
  induction ps with
  | nil => simp [cleared,plotted,Moments.poly]
  | cons t ps ih =>
    rcases t with ⟨n,j,i⟩
    have he : (precision:ℝ)*(source i-a-p*log n+c*n) =
        (precision:ℝ)*source i-intercept a p c-slope p c*predictor n-c*residualSize n := by
      unfold intercept slope residualSize predictor
      ring
    rw [cleared,cleared,add_sub_add_comm,mul_add,ih,mul_sub,← mul_pow,he]
    simp only [plotted,Moments.add,Moments.poly,sub_zero,zero_mul,add_zero]
    ring

/-- No different triple can improve or match this fit. -/
def OptimalChart (a p c : ℝ) :=
  ∀ x y z, chartLoss x y z (sizes.zip diamonds) ≤ chartLoss a p c (sizes.zip diamonds) →
    x = a ∧ y = p ∧ z = c

/-- Recover the actual regression by dividing all parameters by the
axis denominator. -/
theorem chart_minimum {m : Moments} (hm : m = plotted (sizes.zip diamonds))
    (hn : 0 < m.count) (hv : 0 < m.varX) (hd : 0 < m.det) :
    ∃ a p : ℝ, OptimalChart a p (m.num/m.det/440102) := by
  obtain ⟨a,p,h⟩ := minimize (fun a p c => cleared a p c (sizes.zip diamonds))
    (fun a p c => by rw [hm,reduction]) hn hv hd
  refine ⟨a/440102,p/440102,?_⟩
  intro x y z he
  have ht := h (440102*x) (440102*y) (440102*z) (by
    rw [conversion,conversion]
    simp only [mul_div_cancel_left₀ _ (by norm_num : (440102:ℝ) ≠ 0)]
    exact mul_le_mul_of_nonneg_left he (sq_nonneg _))
  exact ⟨by linarith only [ht.1],by linarith only [ht.2.1],by linarith only [ht.2.2]⟩

end Display

end TripleFit

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
