/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.ScopeTests
public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.FixedGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Comparison with an arbitrary proposed single-exponential coefficient

The exponent h counts the auxiliary bits. The arity is h+1.
The estimates are normalized by the root count of the fixed active
group, or by the entire sum of root degrees for random partitions.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.GridExample

open PredicateFour.Typicality Dependence

variable {h s d m : ℕ} (e : Fin m ≃ Center h s × Fin d)
variable (hm : 0 < m) (hh : 3 ≤ h) {C : ℝ}

private theorem reduce (h₀ : (d:ℝ) ≤ Holes.size h ^ 2)
    (hr : Holes.size h ^ 2 * (3*Real.exp (-Holes.size h/1024)) <
      Real.exp (-C*((h:ℝ)+1)))
    {w : ℝ} (hw : w ≤ Real.exp (-Holes.size h/1024)) :
    d * (2*Real.exp (-Holes.size h/1024) + w) < Real.exp (-C*((h:ℝ)+1)) := by
  refine lt_of_le_of_lt ?_ hr
  exact (mul_le_mul_of_nonneg_left (by linarith only [hw] :
    2*Real.exp (-Holes.size h/1024) + w ≤ 3*Real.exp (-Holes.size h/1024))
    (Nat.cast_nonneg d)).trans (mul_le_mul_of_nonneg_right h₀ (by positivity))

/-- A bound on the conditional contribution in (6.15). -/
theorem group_lt (c : Center h s) (b : Site h s d → Bool) (hd : 0 < d)
    (hc : 2*(d:ℝ) = Holes.size h)
    (hr : Holes.size h ^ 2 * (3*Real.exp (-Holes.size h/1024)) <
      Real.exp (-C*((h:ℝ)+1))) :
    uniformCube.expect (fun x => MeanRule.response (family e hm hh) (Sum.inl c)
      allCenters x b) <
    Real.exp (-C*((h:ℝ)+1)) * Real.sqrt (Greedy.active (scope e) allCenters (Sum.inl c)).card := by
  have hn := Holes.eight hh
  have h₀ : (d:ℝ) ≤ Holes.size h ^ 2 := by nlinarith only [hn,hc]
  have hx := reduce h₀ hr (Real.exp_nonneg _)
  rw [add_zero] at hx
  rw [active_all,center_degree]
  exact ((fixed_gain e hm hh c b hc).trans_lt hx).trans_le
    (le_mul_of_one_le_right (Real.exp_nonneg _) (Real.one_le_sqrt.mpr (by exact_mod_cast hd)))

/-- The first inequality in (6.19) fails with the proposed coefficient. -/
theorem total_lt (b : Site h s d → Bool) (hs : 0 < s) (hd : 0 < d)
    (hc : 2*(d:ℝ) = Holes.size h * Holes.size h)
    (hr : Holes.size h ^ 2 * (3*Real.exp (-Holes.size h/1024)) <
      Real.exp (-C*((h:ℝ)+1)))
    (hw : ((h:ℝ)+1)/Real.sqrt s ≤ Real.exp (-Holes.size h/1024)) :
    Centered.average (family e hm hh) b <
      Real.exp (-C*((h:ℝ)+1)) * (∑ v, Real.sqrt (atVertex (scope e) v).card) := by
  have h₀ : (d:ℝ) ≤ Holes.size h ^ 2 := by
    rw [sq,← hc]
    linarith only [Nat.cast_nonneg (α := ℝ) d]
  have hn : 0 < (Fintype.card (Center h s):ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0,hs⟩⟩)
  refine (total e hm hh b hs hc).trans_lt
    ((mul_lt_mul_of_pos_left (reduce h₀ hr hw) hn).trans_le ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (roots e hd) (Real.exp_nonneg _)

end Qatlib.Papers.QAOACSP16.MainResults.GridExample
