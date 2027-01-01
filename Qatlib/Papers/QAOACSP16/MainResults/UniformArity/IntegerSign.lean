/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.MeanRule.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A comparison sign with exactly zero signed correlation

Every observation using its own integer jump is zero. For any other
observation the comparison sign is unchanged if its label is deleted.
The comparison therefore has zero score after averaging the inputs.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.IntegralJump

open Greedy Dependence
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-- The sign selected when a displacement lies strictly between −1 and 0. -/
def side (z : ℤ) : ℝ := if 0 < z then 1 else -1

/-- No tie convention can change this sign in the open unit interval. -/
theorem agree {x y : ℝ} {z : ℤ} (h : 2*x = z+y) (hl : -1 < y) (hr : y < 0)
    (b : Bool) : Smooth.sign b x = side z := by
  by_cases hz : 0 < z
  · have hp : 0 < x := by linarith [(show (1:ℝ) ≤ z by exact_mod_cast hz)]
    simp [Smooth.sign,Centered.choose,hp,PredicateFour.CSPFamily.sgn,side,hz]
  · have hn : x < 0 := by linarith [(show (z:ℝ) ≤ 0 by exact_mod_cast le_of_not_gt hz)]
    simp [Smooth.sign,Centered.choose,hn,not_lt.mpr hn.le,PredicateFour.CSPFamily.sgn,side,hz]

variable {P : Type} {m : ℕ} (J : Fin m → P → ℤ) (S : Finset (Fin m))

/-- The accumulated integer part of the doubled centered derivative. -/
def total (ω : Fin m → P) := ∑ i ∈ S, J i (ω i)

/-- A deleted sign only depends on the other labels. -/
theorem uses_rest (i : Fin m) :
    uses (S.erase i) (fun ω => side (total J (S.erase i) ω)) := by
  intro ω ψ h
  exact congrArg side (Finset.sum_congr rfl fun t ht => congrArg (J t) (h t ht))

variable [Fintype P] [DecidableEq P] (p : Fin m → FinDist P) (u : Fin m → P → ℝ)

/-- Vanishing correlation for the comparison sign. This holds for an
arbitrary list of active labels without conditioning on the displacement. -/
theorem cancellation (hc : ∀ i, (p i).expect (u i) = 0)
    (hs : ∀ i ∈ S, ∀ t, u i t = 0 ∨ J i t = 0) :
    (independentSampleLaw p).expect (fun ω => subtotal u S ω * side (total J S ω)) = 0 := by
  have he (ω : Fin m → P) : subtotal u S ω * side (total J S ω) =
      ∑ i ∈ S, side (total J (S.erase i) ω) * u i (ω i) := by
    rw [subtotal,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rcases hs i hi (ω i) with h|h
    · rw [h,zero_mul,mul_zero]
    have ht : total J S ω = total J (S.erase i) ω := by
      rw [total,← Finset.add_sum_erase _ _ hi,h,zero_add,total]
    rw [ht,mul_comm]
  rw [funext he,Avg.collect (independentSampleLaw p) S
    (fun i ω => side (total J (S.erase i) ω) * u i (ω i))]
  exact Finset.sum_eq_zero fun i _ => Greedy.cancel p (u i) (uses_rest J S i)
    (Finset.notMem_erase _ _) (hc i)

end Qatlib.Papers.QAOACSP16.MainResults.IntegralJump
