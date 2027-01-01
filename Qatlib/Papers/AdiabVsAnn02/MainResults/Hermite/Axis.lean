/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Precision
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reparametrizing the scalar variational levels for finite spectral bounds
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite

open Real

open Critical BushGap Finset Filter Oscillator
open scoped Topology

variable {n i j k l m p : ℕ} {s a b h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g c : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ} {D : Grid}

/-- Coefficient of the tilt with the sign removed. -/
def bias := -firstPower

/-- Potential after removing the additive constant. The parameter a
is the quadratic coefficient itself and ranges over the whole real line. -/
def quartic (a x : ℝ) := fourthPower*x^4+a*x^2-bias*x

/-- Detuning with the specified quadratic coefficient. -/
def time (a : ℝ) := a/secondPower

/-- The common scalar reference used in both variational levels. -/
def origin (a : ℝ) := constantTerm (time a)+shiftBy (time a)

/-- Unshifted variational value for the first or second energy. -/
def energy (q : Bool) (a : ℝ) := scalar q (time a) (shiftBy (time a))-origin a

/-- Splitting as a function of the quadratic coefficient. -/
def separation (a : ℝ) := energy true a-energy false a

/-- The time-to-quadratic map is nondegenerate. -/
theorem second_neg : secondPower < 0 := by
  rw [second_formula]
  have hp := Bifurcation.root_pos
  exact div_neg_of_neg_of_pos (by exact neg_neg_of_pos (by positivity)) (by positivity)

/-- Every real quadratic coefficient occurs exactly at its chosen detuning. -/
theorem value_time (a : ℝ) : secondPower*time a = a :=
  mul_div_cancel₀ _ second_neg.ne

/-- The rescaling of time is invertible. -/
theorem time_value (α : ℝ) : time (secondPower*α) = α :=
  mul_div_cancel_left₀ _ second_neg.ne

/-- The unshifted quartic plus its scalar reference is the potential in
the first-term variational problem. -/
theorem shifted (a x : ℝ) :
    quartic a x+origin a = Oscillator.potential (time a) x+shiftBy (time a) := by
  rw [quartic,bias,origin,polynomial,value_time]
  ring

/-- The shifted quartic controls the second moment with positive slack. -/
theorem potential_bound (a x : ℝ) : x^2+2 ≤ quartic a x+origin a :=
  (shifted a x).symm ▸ (shift_high (time a)).bound x

/-- Realignment of the two shifted levels cancels the common origin. -/
theorem separation_eq (a : ℝ) : separation a = splitting (time a) := by
  rw [separation,energy,energy,splitting]
  ring

/-- The original coefficient is bounded above by each test splitting. -/
theorem leading_upper (a : ℝ) : leading ≤ separation a :=
  (leading_le (time a)).trans_eq (separation_eq a).symm

/-- A lower bound valid for every real quadratic coefficient gives the
same bound on the minimum along the complete physical path. -/
theorem leading_lower (h : ∀ a, L ≤ separation a) : L ≤ leading := by
  obtain ⟨α,ha,_⟩ := leading_attained
  have hh := h (secondPower*α)
  rwa [separation_eq,time_value,ha] at hh

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
