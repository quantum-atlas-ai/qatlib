/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Schedule.Obstruction
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Two preparations with identical ordinary averages and distinct weighted means
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Ordinary

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt cos sin)
variable {w : ℝ}

/-- One marked and three unmarked addresses, a two-qubit register. -/
abbrev Register := StateIndex Unit (Fin 3)

/-- The marked coordinate is listed first. -/
def state (x y z r : ℂ) : QState Register :=
  Sum.elim (fun _ => x) ![y,z,r]

/-- The reference has full support but not all of its signs coincide. -/
def η : QState Register := state (1/2) (1/2) (-(1/2)) (1/2)

/-- Common normalizing amplitude. -/
def c : ℝ := sqrt (1/5)

/-- The first preparation. -/
def a : QState Register := state c (2*c) 0 0

/-- The second preparation interchanges two ordinary unmarked amplitudes. -/
def b : QState Register := state c 0 (2*c) 0

/-- Sign rotation at π. -/
theorem turn : phase pi = -1 := by rw [cartesian];simp

/-- All four amplitudes of the reference are nonzero. -/
theorem supported (i : Register) : η i ≠ 0 := by
  cases i with
  | inl i => norm_num [η,state]
  | inr j => fin_cases j <;> norm_num [η,state]

/-- The actual reference weight is one quarter. -/
theorem weight : mass (good η) = 1/4 := by
  norm_num [mass,good,η,state]

/-- The square of the real input scale. -/
theorem square : c^2 = 1/5 := Real.sq_sqrt (by norm_num)

/-- All three vectors are normalized. -/
theorem normalized : Normalized η ∧ Normalized a ∧ Normalized b := by
  norm_num [Normalized,Fintype.sum_sum_type,η,a,b,state,Fin.sum_univ_succ,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,square]

/-- The ordinary marked and unmarked means and the raw second moments
agree. The weighted unmarked means in the source recurrence differ. -/
theorem separate :
    good a () = good b () ∧
    (∑ j, bad a j) / (3:ℂ) = (∑ j, bad b j) / (3:ℂ) ∧
    mass (bad a) = mass (bad b) ∧ l η a ≠ l η b := by
  have hc : (c:ℂ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by unfold c;positivity)
  norm_num [good,bad,η,a,b,state,mass,l,mean,overlap,Fin.sum_univ_succ]
  field_simp
  intro he
  norm_num at he

end Qatlib.Papers.RecurGrover00.MainResults.Ordinary
