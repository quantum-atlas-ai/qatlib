/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.AppendixSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The actual antiderivative and its series in Appendix F

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.QubitPauli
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


namespace Appendix

open PhaseCircuit Filter Set
variable {C : ℝ}


/-- The integral appearing to the right of the printed F₂ identity. -/
def area (x : ℝ) := ∫ t in (0:ℝ)..x, -Real.log (1-t)

/-- Coefficients after termwise integration of the logarithm series. -/
def integrated (x : ℝ) (n : ℕ) := x^(n+2)/(((n:ℝ)+1)*(n+2))

/-- The coefficients printed on the left of the same identity. -/
def printedTerm (x : ℝ) (n : ℕ) := x^(n+2)/((n:ℝ)+2)^2

/-- Evaluation by a primitive on the full stated interval. -/
theorem integral_eq (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    area x = x+(1-x)*Real.log (1-x) := by
  let f := fun t : ℝ => t + (1-t)*Real.log (1-t)
  have hh : ∀ t ∈ uIcc (0:ℝ) x, 0 < 1-t := by
    rw [uIcc_of_le hx]
    exact fun t ht => by linarith [ht.2]
  have hf : ∀ t ∈ uIcc (0:ℝ) x, HasDerivAt f (-Real.log (1-t)) t := by
    intro t ht
    have h := (hasDerivAt_id' t).const_sub 1
    convert! (hasDerivAt_id' t).add (h.mul (h.log (hh t ht).ne')) using 1
    have hn := hh t ht
    field_simp
    ring
  have hi : IntervalIntegrable (fun t => -Real.log (1-t)) MeasureTheory.volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    exact ((continuousOn_const.sub continuousOn_id).log (fun t ht => (hh _ ht).ne')).neg
  rw [area,intervalIntegral.integral_eq_sub_of_hasDerivAt hf hi]
  simp [f]

/-- Recover the correct denominator by subtracting two shifted logarithm series. -/
theorem integrated_sum (hx : 0 ≤ x) (hu : x ≤ 1/2) : HasSum (integrated x) (area x) := by
  have he : |x| < 1 := by rw [abs_of_nonneg hx];linarith
  have hl := Real.hasSum_pow_div_log_of_abs_lt_one he
  have hh := (hl.mul_left x).sub ((hasSum_nat_add_iff' 1).mpr hl)
  have hi : (fun n : ℕ => x*(x^(n+1)/((n:ℝ)+1))-x^(n+1+1)/(((n+1:ℕ):ℝ)+1)) =
      integrated x := by
    funext n
    unfold integrated
    rw [show n+2=n+1+1 by omega,pow_succ x (n+1)]
    push_cast
    rw [show (n:ℝ)+1+1 = n+2 by ring]
    field_simp
    ring
  rw [hi] at hh
  rw [integral_eq hx hu]
  convert! hh using 1
  simp
  ring

end Appendix

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
