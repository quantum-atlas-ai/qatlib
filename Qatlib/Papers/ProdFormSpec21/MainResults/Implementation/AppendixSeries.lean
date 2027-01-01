/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.SpinEcho
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The geometric and logarithmic sums in Appendix F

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


/-- The logarithmic series with its removable value at zero. -/
def firstSeries (x : ℝ) := ∑' n : ℕ, x^n/((n:ℝ)+1)

/-- The geometric term in the paper is at most one plus twice the argument. -/
theorem geometric (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    (∑' n : ℕ, x^n) = 1/(1-x) ∧ 1/(1-x) ≤ 1+2*x := by
  have hh : x < 1 := by linarith
  rw [one_div,(hasSum_geometric_of_lt_one hx hh).tsum_eq,inv_le_iff_one_le_mul₀ (by linarith)]
  exact ⟨rfl,by nlinarith⟩

/-- Summability on the whole interval, with the origin included. -/
theorem first_summable (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    Summable (fun n : ℕ => x^n/((n:ℝ)+1)) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun i => ?_)
    (hasSum_geometric_of_lt_one hx (by linarith)).summable
  exact div_le_self (by positivity) (le_add_of_nonneg_left (by positivity))

/-- Recover the numerator directly from the converging series, before any division by x. -/
theorem first_product (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    x*firstSeries x = -Real.log (1-x) := by
  have hh := (first_summable hx hu).hasSum.mul_left x
  have he : |x| < 1 := by rw [abs_of_nonneg hx];linarith
  have hl := Real.hasSum_pow_div_log_of_abs_lt_one he
  simp only [pow_succ',mul_div_assoc] at hl
  exact hh.unique hl

/-- The quotient is justified for positive arguments. -/
theorem first_quotient (hx : 0 < x) (hu : x ≤ 1/2) :
    firstSeries x = -Real.log (1-x)/x :=
  (eq_div_iff hx.ne').mpr ((mul_comm _ _).trans (first_product hx.le hu))

/-- The uniform majorant and the separate value at the removable singularity. -/
theorem first_bounds (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    1 ≤ firstSeries x ∧ firstSeries x ≤ 1+x := by
  have hf := first_summable hx hu
  have hm := (hasSum_geometric_of_lt_one hx (by linarith)).mul_left (x/2)
  have ht (n : ℕ) : x^(n+1)/(((n+1:ℕ):ℝ)+1) ≤ x/2*x^n := by
    rw [pow_succ',show x/2*x^n=x*x^n/2 by ring]
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hh := (summable_nat_add_iff 1).mpr hf
  have hb := hh.tsum_le_tsum ht hm.summable
  rw [hm.tsum_eq] at hb
  have hp := mul_le_mul_of_nonneg_left (geometric hx hu).2 (by positivity : 0 ≤ x/2)
  rw [one_div] at hp
  have hz : 0 ≤ ∑' n : ℕ, x^(n+1)/(((n+1:ℕ):ℝ)+1) := tsum_nonneg fun _ => by positivity
  rw [firstSeries,hf.tsum_eq_zero_add]
  norm_num only [pow_zero,Nat.cast_zero,zero_add,div_one]
  constructor <;> nlinarith only [hz,hp,hb,mul_le_mul_of_nonneg_left hu hx,hx]

end Appendix

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
