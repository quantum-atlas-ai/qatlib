/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Primitive
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The action as a difference of elementary values for every fixed q
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real

open Triple ActionRate

variable {q : ℕ} {s a b x θ φ : ℝ}

private theorem inside (h : Wells q s θ φ)
    (hx : x ∈ Set.Icc (weight θ) (weight φ)) : x ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨(locations h).1.1.trans_le hx.1,hx.2.trans_lt (locations h).2.1.2⟩

/-- The primitive extends continuously to both turning points. -/
theorem primitiveAt_cont (hq : 3 ≤ q) (h : Wells q s θ φ) :
    ContinuousOn (primitiveAt q s (weight θ) (weight φ)) (Set.Icc (weight θ) (weight φ)) := by
  have hc : ContinuousOn ((auxiliary q s).endpoint (weight θ) (weight φ))
      (Set.Icc (weight θ) (weight φ)) :=
    fun _ hx => (elementary_deriv hq h (inside h hx).2).continuousAt.continuousWithinAt
  exact hc.add (continuousOn_id.mul ((momentum_cont q h.1.2).mono (fun _ hx => inside h hx)))

private theorem comparison (hq : 3 ≤ q) (h : Wells q s θ φ) :
    let f := fun x => primitiveAt q s (weight θ) (weight φ) x-primitive q s x
    f (weight φ) = f (weight θ) := by
  intro f
  have hab := (locations h).2.2
  have hc : ContinuousOn f (Set.Icc (weight θ) (weight φ)) :=
    (primitiveAt_cont hq h).sub ((primitive_cont q h.1.2).mono (fun _ hx => inside h hx))
  have ht : ∀ x ∈ Set.Ioo (weight θ) (weight φ), HasDerivAt f 0 x := by
    intro x hx
    simpa only [sub_self] using! (integrated hq h hx).sub
      (primitive_deriv q h.1.2 (inside h (Set.Ioo_subset_Icc_self hx)))
  obtain ⟨x,_,he⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hab hc ht
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_pos.mpr hab).ne')

/-- For every original q, the action in Eq. (26) is the difference
of two values involving only square roots, logarithms and arithmetic.
No derivative of the phase at a turning point is required. -/
theorem action_formula (hq : 3 ≤ q) (h : Wells q s θ φ) :
    instantonAction q s θ φ =
      (auxiliary q s).endpoint (weight θ) (weight φ) (weight φ)-
      (auxiliary q s).endpoint (weight θ) (weight φ) (weight θ) := by
  have he := comparison hq h
  dsimp only [primitiveAt] at he
  rw [phase_zero h.2.2.2.1.scaled,phase_zero h.2.2.2.2.scaled] at he
  rw [action_eq h]
  linarith only [he]

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
