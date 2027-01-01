/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Conditional.Trace
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The conditional total in the proof of Theorem 3
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Conditional

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}



open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.AmplitudeSearch.InterruptMin
open Qatlib.Concepts.SearchStopping.UnknownCount
open Real (sin cos)
variable {I : Type*} [Fintype I] [DecidableEq I] {A : Finset I} {p : Parameters}

/-- The first crossing is exactly the ceiling of the logarithm used
in the paper, including equality at a power and the zero exponent. -/
theorem threshold (p : Parameters) : Crossing p ⌈Real.logb (6/5) (1/scale p)⌉₊ := by
  have hs := scale_pos p
  have hl : (1:ℝ) < 6/5 := by norm_num
  rw [crossing_iff]
  constructor
  · rw [← Real.rpow_natCast,← Real.logb_le_iff_le_rpow hl (by positivity)]
    exact Nat.le_ceil _
  intro i hi
  rw [← Real.rpow_natCast,← Real.lt_logb_iff_rpow_lt hl (by positivity)]
  exact Nat.lt_ceil.mp hi

/-- The conditional distribution retains a complete measured terminal
history, including its preceding failures. Its mass is one and only
marked outputs are charged. -/
theorem normalized (ha : 0 < A.card) (hb : A.card < Fintype.card I)
    (hp : Models p A) (L : ℕ) :
    HasSum (conditional A L) 1 ∧
      ∀ x, 0 ≤ conditional A L x ∧ (TerminalOutput x ∉ A → conditional A L x = 0) := by
  have hn := ha.trans hb
  have hr := reached hn hp L
  constructor
  · have he := (retained_sum ha hb L).div_const (RetryReach A (samples I) L)
    rw [div_self hr.ne'] at he
    exact he
  intro x
  refine ⟨div_nonneg (retained_pos hn A L x) hr.le,fun h => ?_⟩
  have hz := ((search_terminal_stage_law hn A _ (samples_pos hn) x.1).1 x.2).2 h
  simp [conditional,retained,TerminalMass,hz]

/-- For every nonempty target set in the working range, conditioning
on having reached the critical stage gives a prefix mean below three
critical widths and a complete iteration mean at most nine halves of
that width. The cost includes all failed trials before and after the
crossing. This recovers the total without the false three-halves
tail estimate. -/
theorem conditional_total (ha : 0 < A.card) (hb : 4*A.card ≤ 3*Fintype.card I) :
    ∃ θ : ℝ, 0 < θ ∧ θ < pi/2 ∧ sin θ ^ 2 = (A.card:ℝ)/Fintype.card I ∧
      let m₀ := 1/sin (2*θ)
      let L := ⌈Real.logb (6/5) m₀⌉₊
      let m := samples I
      0 < RetryReach A m L ∧
      LiveIterationCost A m L / RetryReach A m L < 3*m₀ ∧
      HasSum (conditional A L) 1 ∧
      (∀ x, 0 ≤ conditional A L x ∧ (TerminalOutput x ∉ A → conditional A L x = 0)) ∧
      ∃ q : ℝ, HasSum (fun x => conditional A L x * (TerminalCost m x:ℝ)) q ∧ q ≤ 9/2*m₀ := by
  obtain ⟨p,hp⟩ := physical ha hb
  obtain ⟨hl,hu⟩ := principal p
  have ht : A.card < Fintype.card I := by omega
  have hn := ha.trans ht
  let L := ⌈Real.logb (6/5) (1/scale p)⌉₊
  have hL : Crossing p L := threshold p
  obtain ⟨hm,hv⟩ := normalized ha ht hp L
  obtain ⟨q,hq,he⟩ := tail_cost hn hp hL
  refine ⟨p.angle/2,hl,hu,hp.1,?_⟩
  rw [show 2*(p.angle/2) = p.angle by ring]
  refine ⟨reached hn hp L,prefix_conditional hn hp hL,hm,hv,_,?_,he⟩
  have hz := (retained_cost hn hq).div_const (RetryReach A (samples I) L)
  simpa only [conditional,div_mul_eq_mul_div,L,scale] using! hz

end Qatlib.Papers.QSearchBoyer98.MainResults.Conditional
