/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Actions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Small-step angular separation and principal phase errors
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Foundations.PureStateMath.BornBridge
open scoped InnerProductSpace
variable {u v w z : EuclideanSpace ℂ ι} {a b c : ℂ}
variable {e f : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)} {i j : ι} {J K : Finset ι}


/-- A scalar unitary phase with a real angle. -/
def phase (x : ℝ) := Complex.exp (Complex.I * (x:ℂ))

/-- Every real angle produces a unit complex number. -/
theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  rw [phase,Complex.norm_exp]
  simp

/-- Phase multiplication adds signed angles. -/
theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  rw [phase,Complex.ofReal_add,mul_add,Complex.exp_add]
  rfl

/-- The ordinary Euclidean chord can be evaluated after
subtracting the common phase. -/
theorem phase_distance (x y : ℝ) :
    ‖phase x - phase y‖ = ‖phase (x-y)-1‖ := by
  have hx : phase x = phase (x-y)*phase y := by rw [← phase_add,sub_add_cancel]
  rw [hx,← sub_one_mul,norm_mul,phase_norm,mul_one]

/-- In a semicircle the chord length is at least half the
angular distance. -/
theorem chord (h : |x| ≤ Real.pi) : |x|/2 ≤ ‖phase x - 1‖ := by
  have hx : |x/2| ≤ Real.pi/2 := by rw [abs_div];norm_num;linarith
  have hh := Real.mul_abs_le_abs_sin hx
  rw [phase,Complex.norm_exp_I_mul_ofReal_sub_one,
    show ‖2 * Real.sin (x/2)‖ = 2 * |Real.sin (x/2)| by simp]
  have hp : 1/2 ≤ 2/Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_four]
  have hl := (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans hh
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hl
  linarith only [hl]

/-- The absolute principal argument is controlled by distance
from one, including at zero under the principal-argument convention. -/
theorem argument_le (a : ℂ) : |a.arg| ≤ 4 * ‖a-1‖ := by
  have he : (‖a‖:ℂ) * phase a.arg = a := by
    rw [phase,mul_comm Complex.I,Complex.norm_mul_exp_arg_mul_I]
  have ht : ‖phase a.arg-a‖ ≤ ‖a-1‖ := by
    calc
      _ = ‖phase a.arg - (‖a‖:ℂ) * phase a.arg‖ := by rw [he]
      _ = |‖a‖-1| := by
        rw [← one_sub_mul,norm_mul,phase_norm,mul_one,norm_sub_rev,
          ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      _ ≤ _ := by simpa using abs_norm_sub_norm_le a (1:ℂ)
  have hu := norm_sub_le_norm_sub_add_norm_sub (phase a.arg) a 1
  linarith only [chord (Complex.abs_arg_le_pi a),ht,hu]

/-- Distinct real energies stay separated as phases whenever
the step avoids a wrap between them. -/
theorem phase_gap (ht : 0 < t) (hg : gap ≤ |x-y|) (hh : t*|x-y| ≤ Real.pi) :
    t*gap/2 ≤ ‖phase (-t*x) - phase (-t*y)‖ := by
  have he : |-t*x - -t*y| = t*|x-y| := by
    rw [← mul_sub,abs_mul,abs_neg,abs_of_pos ht]
  rw [phase_distance]
  refine le_trans ?_ (chord (he.trans_le hh))
  rw [he]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg ht.le) (by norm_num)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
