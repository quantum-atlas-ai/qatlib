/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule.Agreement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Turn a step-size condition into an explicit accuracy budget

We use the ordered product convention in Eq. (1) of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

variable {D N k d w m n L : ℕ} {τ υ : Type*}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {xs ys zs : List (Matrix (Fin D) (Fin D) ℂ)}
variable {op : τ → Matrix (Fin D) (Fin D) ℂ} {sites : τ → Finset (Fin N)}
variable {us vs : List τ} {gs hs : List (List τ)}
variable {ps : List (τ × τ)} {bs : List (List (τ × τ))}
variable {t ε gap δ J C : ℝ}

/-- The step size of Corollary 2 leaves a fixed fraction of the error budget
for the substitution of the rescheduled product. -/
theorem cumulative (hn : 0 < N) (hJ : 0 < J) (hL : 0 < L) (ht : 0 < t) (he : 0 < ε)
    (hδ : t/L ≤ Real.sqrt (ε/t)*min 1 gap/(10*J*N)) :
    (L:ℝ) * (6*(t/L)^3*(J*N)^2) ≤ 3*ε/50 := by
  have hu := (le_div_iff₀ (by positivity : (0:ℝ) < 10*J*N)).mp hδ
  have hx := mul_le_mul_of_nonneg_left (min_le_left 1 gap) (Real.sqrt_nonneg (ε/t))
  have hy : t/L * (J*N) ≤ Real.sqrt (ε/t)/10 := by linarith only [hu, hx]
  have hs := pow_le_pow_left₀ (by positivity) hy 2
  rw [div_pow, Real.sq_sqrt (by positivity)] at hs
  calc
    _ = 6*t*(t/L*(J*N))^2 := by field_simp
    _ ≤ 6*t*(ε/t/10^2) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by field_simp; ring

/-- The same linear-size budget controls the original step. -/
theorem original_size (h : Supported op sites gs.flatten) (hj : 0 < J)
    (hJ : ∑ j, (strength op sites j gs.flatten)^2 ≤ J^2*N) (k d : ℕ) :
    LinearSize (labelledLayers op gs) N (factor k d J) := by
  have ho : 1 ≤ overhead k d := by unfold overhead; exact le_add_of_nonneg_right (by positivity)
  have hv := le_mul_of_one_le_left hj.le ho
  exact strength_size (hj.le.trans hv) h (hJ.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hj.le hv 2) (Nat.cast_nonneg _)))

open PhaseCircuit

/-- Explicit resolution bound for the discrepancy after any number of controlled powers. -/
theorem power_resolution (hn : 0 < N) (hJ : 0 < J) (hL : 0 < L) (ht : 0 < t) (he : 0 < ε)
    (hx : HermitianLayers xs) (hy : HermitianLayers ys)
    (hs : xs.sum = ys.sum) (hc : leading xs = leading ys)
    (ha : LinearSize xs N J) (hb : LinearSize ys N J)
    (hδ : t/L ≤ Real.sqrt (ε/t)*min 1 gap/(10*J*N)) (m : ℕ) :
    ‖(productStep (t/L) xs ^ L)^m - (productStep (t/L) ys ^ L)^m‖ ≤ m*(3*ε/50) :=
  (power_agreement hx hy hs hc ha hb (by positivity) L m).trans
    (mul_le_mul_of_nonneg_left (cumulative hn hJ hL ht he hδ) (Nat.cast_nonneg _))

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule
