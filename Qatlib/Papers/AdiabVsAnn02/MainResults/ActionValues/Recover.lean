/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Brackets
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Normalized
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An exact expression at the unique positive root of a quartic
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real

open Triple ActionRate

variable {q : ℕ} {s a b x θ φ : ℝ}

/-- Distance between the two wells as determined by the quartic root. -/
def distance (e d : ℝ) := √(center e d^2-4*product e d)

/-- Smaller weight coordinate on the physical branch. -/
def small (e d : ℝ) := (center e d-distance e d)/2

/-- Larger weight coordinate on the physical branch. -/
def large (e d : ℝ) := (center e d+distance e d)/2

/-- Only square roots, arithmetic and two real logarithms remain. -/
def exactValue (e d : ℝ) := answer (2+e) (small e d) (large e d)

/-- Each arity in the original family has one positive root. -/
theorem positive_root (hq : 3 ≤ q) :
    ∃! d, 0 < d ∧ equation (epsilon q) d = 0 := by
  obtain ⟨s,hs,_⟩ := transition hq
  obtain ⟨θ,φ,h⟩ := hs.wells
  have hd := shift_pos hq h
  have he := (reduction hq h).2.2
  exact ⟨_,⟨hd,he⟩,fun _ hy => equation_unique (epsilon_range hq) hy.1 hd hy.2 he⟩

/-- Both contact locations are recovered without solving a variational
problem after the positive scalar root is known. -/
theorem recover (hq : 3 ≤ q) (h : Wells q s θ φ) {d : ℝ} (hd : 0 < d)
    (he : equation (epsilon q) d = 0) :
    weight θ = small (epsilon q) d ∧ weight φ = large (epsilon q) d := by
  obtain ⟨h₁,h₂,h₃⟩ := reduction hq h
  have ht := equation_unique (epsilon_range hq) hd (shift_pos hq h) he h₃
  have hab := (locations h).2.2
  unfold small large distance
  rw [ht,← h₁,← h₂,show (weight θ+weight φ)^2-4*(weight θ*weight φ) =
    (weight φ-weight θ)^2 by ring,sqrt_sq (sub_pos.mpr hab).le]
  constructor <;> ring

/-- For any original coexistence angles and time, the action is
obtained by evaluating the same elementary expression. -/
theorem exact_value (hq : 3 ≤ q) (h : Wells q s θ φ) {d : ℝ} (hd : 0 < d)
    (he : equation (epsilon q) d = 0) :
    instantonAction q s θ φ = exactValue (epsilon q) d := by
  obtain ⟨h₁,h₂⟩ := recover hq h hd he
  rw [normalized hq h,h₁,h₂]
  rfl

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
