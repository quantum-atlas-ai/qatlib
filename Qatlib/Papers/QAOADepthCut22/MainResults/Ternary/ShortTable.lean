/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.ShortEight
public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.ShortNine
public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.ShortTen
public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Eleven
public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Optimum

@[expose] public section

/-!
# The first eleven fixed inputs of Table 4

Each row is evaluated with its own list of angles. The first row uses
the analytic angles and the others use the displayed decimal inputs.
These are feasible values and do not give upper bounds on the optimum
at depths greater than one.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

open Definitions Message Hyper.Padding

namespace Short

/-- The angle lists for the verified rows, ordered as mixer and cost.
At depth one the mixer has the exact value π/8. -/
def setting (p : ℕ) : (Fin p → ℝ) × (Fin p → ℝ) :=
  if p = 1 then (fun _ => Real.pi/8, fun _ => 1/2)
  else if h : p = 11 then (fun i => tableBeta (Fin.cast h i),fun i => tableGamma (Fin.cast h i))
  else (beta p,gamma p)

private theorem first :
    ⌊10000 * (nuPInf (OneLayer.angle (Real.pi/8)) (OneLayer.angle (1/2))).re + 1/2⌋₊ = 3033 := by
  rw [OneLayer.infinite_value,Complex.ofReal_re,show (4:ℝ)*(Real.pi/8) = Real.pi/2 by ring,
    Real.sin_pi_div_two,one_mul,show (-2:ℝ)*(1/2)^2 = -(1/2) by ring]
  obtain ⟨hl,hu⟩ := OneLayer.table_one_rounding
  apply (Nat.floor_eq_iff (by linarith)).2
  norm_num
  constructor <;> linarith

/-- At every depth from one through eleven the independently printed
input attains the four-digit rounding shown in Table 1. -/
theorem through_eleven (p : ℕ) (hl : 1 ≤ p) (hu : p ≤ 11) :
    ⌊10000 * (nuPInf (setting p).1 (setting p).2).re + 1/2⌋₊ = target p := by
  by_cases h1 : p = 1
  · subst p
    exact first
  by_cases h11 : p = 11
  · subst p
    exact Printed.rounded
  rw [setting,ite_eq_right h1,dite_eq_right h11]
  by_cases h8 : p ≤ 8
  · exact through_eight p (by omega) h8
  have hp : p = 9 ∨ p = 10 := by omega
  rcases hp with rfl|rfl
  · exact row9
  · exact row10

end Short

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
