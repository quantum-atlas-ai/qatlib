/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Ordinary.Input
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# All integer readouts on the two preparations
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Ordinary

open Word Modes Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt cos sin)

/-- The linear term added in the signed step, specialized to this reference. -/
def z (x y u r : ℂ) := (-x+y-u+r)/2

/-- All four coordinates of the physical next state. -/
theorem step (x y u r : ℂ) :
    let d := z x y u r
    groverStep pi pi η (state x y u r) = state (d+x) (d-y) (-d-u) (d-r) := by
  intro d
  have he : Complex.exp (Complex.I*(pi:ℂ)) = -1 := turn
  funext i
  cases i with
  | inl i =>
    norm_num [groverStep,GApply,phaseMarked,Fintype.sum_sum_type,Fin.sum_univ_succ,η,state,he,d,z,map_ofNat]
    ring
  | inr i =>
    fin_cases i <;>
      norm_num [groverStep,GApply,phaseMarked,Fintype.sum_sum_type,Fin.sum_univ_succ,η,state,he,d,z,map_ofNat] <;>
      ring

/-- At zero iterations the register yields the norm of its first coordinate. -/
theorem initial (x y u r : ℂ) :
    generalizedSuccess pi pi η (state x y u r) 0 = ‖x‖^2 := by
  rw [readout,success,Component.marked]
  simp [orbit,mass,good,state]

/-- Advancing one step and decrementing the remaining physical circuit
length preserves the reported success probability. -/
theorem advance (v : QState Register) (n : ℕ) :
    generalizedSuccess pi pi η v (n+1) =
      generalizedSuccess pi pi η (groverStep pi pi η v) n := by
  rw [readout,readout,success,success,orbit,orbit,Function.iterate_succ_apply]

/-- All sampled probabilities repeat after three steps, regardless of the initial phase. -/
theorem period_three (v : QState Register) (hv : Normalized v) (n : ℕ) :
    generalizedSuccess pi pi η v (n+3) = generalizedSuccess pi pi η v n := by
  obtain ⟨A,D,φ,_,_,_,h⟩ := physical pi pi η v normalized.1 hv
  rw [h,h,weight,Schedule.frequency,Nat.cast_add,Nat.cast_ofNat,
    show 2*(pi/3*(n+3:ℝ)+φ) = 2*(pi/3*n+φ) + 2*pi by ring,Real.cos_add_two_pi]

end Qatlib.Papers.RecurGrover00.MainResults.Ordinary
