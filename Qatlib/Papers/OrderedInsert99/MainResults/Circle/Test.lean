/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Circle.Residual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Checking integer witnesses for circle positivity
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Circle

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Finset

variable {n k j : ℕ}



/-- Check the integer error at each displacement from one to m. -/
def tailTest (n : ℕ) (w v : ℕ → ℤ) (e : ℕ) : ℕ → Bool
  | 0 => true
  | m+1 => tailTest n w v e m &&
      decide (-(e:ℤ) ≤ w (m+1)-corr n v (m+1)) &&
      decide (w (m+1)-corr n v (m+1) ≤ (e:ℤ))

/-- A positive integer slack at the center covers twice the error
allowance per frequency. This certifies all angles at once. -/
def test (n : ℕ) (w v : ℕ → ℤ) (e : ℕ) : Bool :=
  decide (2*(n:ℤ)*e ≤ w 0-corr n v 0) && tailTest n w v e (n-1)

private theorem tail_ok {w v : ℕ → ℤ} {e m : ℕ}
    (h : tailTest n w v e m = true) (hj : 0 < j) (hu : j ≤ m) :
    -(e:ℤ) ≤ w j-corr n v j ∧ w j-corr n v j ≤ (e:ℤ) := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [tailTest,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases eq_or_lt_of_le hu with h'|h'
    · subst j
      exact ⟨h.1.2,h.2⟩
    exact ih h.1.1 (by omega)

/-- Coefficients with a common positive divisor. -/
def divide (n : ℕ) (d : ℕ) (w : ℕ → ℤ) (i : Fin n) := (w i.val:ℝ)/d

/-- Convert the finite integer test into full-circle positivity for
the actual normalized coefficient sequence. -/
theorem sound [NeZero n] {w v : ℕ → ℤ} {e d : ℕ} (hd : 0 < d)
    (h : test n w v e) {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ (laurentEval (divide n d w) z).re := by
  have hd' : (0:ℝ) < d := by positivity
  refine scaled hd' _ _ ?_
  simp only [divide,mul_div_cancel₀ _ hd'.ne']
  apply le_trans (corr_nonneg n v hz)
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  apply dominate _ _ (Nat.cast_nonneg e) _ _ hz
  · have he := h.1
    simp only [Fin.val_zero]
    exact_mod_cast he
  · intro i hi
    have hh := tail_ok h.2 (j := i.val) (by omega) (by omega)
    rw [abs_le]
    exact_mod_cast hh

end Qatlib.Papers.OrderedInsert99.MainResults.Circle
