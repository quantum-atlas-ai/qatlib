/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.Cubic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Rational interval arithmetic for the four anchor logarithms

The temperature convention is Eq. (31) of [FarhiGoldstoneGutmann2002].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal

open Finset Filter Real
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {l s w : ℝ}

/-- Partial sum for half the logarithm in the ratio variable. -/
def sumRat (y : ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => sumRat y n+y^(2*n+1)/(2*n+1:ℚ)

/-- Symmetric tail budget bounding the omitted odd powers. -/
def radiusRat (y : ℚ) (n : ℕ) := |y|^(2*n+1)/(1-y^2)

/-- Ratio argument chosen so that (1+y)/(1−y) is the desired input. -/
def ratioRat (x : ℚ) := (x-1)/(x+1)

/-- Integer-decidable bounds on both ends of a logarithmic enclosure. -/
def LogTest (x l h : ℚ) (n : ℕ) : Prop :=
  0 < x ∧ |ratioRat x| < 1 ∧
    l ≤ 2*(sumRat (ratioRat x) n-radiusRat (ratioRat x) n) ∧
      2*(sumRat (ratioRat x) n+radiusRat (ratioRat x) n) ≤ h

instance (x l h : ℚ) (n : ℕ) : Decidable (LogTest x l h n) := by
  unfold LogTest
  infer_instance

/-- Transfer rational summation to the real odd-power sum. -/
theorem sum_cast (y : ℚ) (n : ℕ) :
    (sumRat y n:ℝ) = ∑ i ∈ range n, (y:ℝ)^(2*i+1)/(2*i+1) := by
  induction n with
  | zero => simp [sumRat]
  | succ n ih =>
    rw [sumRat,Rat.cast_add,ih,sum_range_succ]
    push_cast
    rfl

/-- Every accepted test bounds the real logarithm, with no use of
floating-point exponentiation or logarithm evaluation. -/
theorem log_test {X L H : ℚ} (h : LogTest X L H n) :
    Real.log (X:ℝ) ∈ Set.Icc (L:ℝ) H := by
  obtain ⟨hx,hz,hl,hu⟩ := h
  have hp : (0:ℝ) < X := by exact_mod_cast hx
  have he : |(ratioRat X:ℝ)| < 1 := by exact_mod_cast hz
  have ha := Real.sum_range_sub_log_div_le he n
  have hm : (1+(ratioRat X:ℝ))/(1-(ratioRat X:ℝ)) = (X:ℝ) := by
    rw [div_eq_iff (sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) he)).ne']
    unfold ratioRat
    push_cast
    field_simp
    ring
  have hr : (radiusRat (ratioRat X) n:ℝ) =
      |(ratioRat X:ℝ)|^(2*n+1)/(1-(ratioRat X:ℝ)^2) := by
    unfold radiusRat
    push_cast
    rfl
  rw [hm,← sum_cast,← hr] at ha
  have hl' : (L:ℝ) ≤ 2*((sumRat (ratioRat X) n:ℝ)-(radiusRat (ratioRat X) n:ℝ)) :=
    by exact_mod_cast hl
  have hu' : 2*((sumRat (ratioRat X) n:ℝ)+(radiusRat (ratioRat X) n:ℝ)) ≤ H :=
    by exact_mod_cast hu
  obtain ⟨hb,hc⟩ := abs_le.mp ha
  constructor <;> linarith only [hl',hu',hb,hc]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal
