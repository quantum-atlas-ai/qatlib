/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Critical.Windows
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The first four critical attempts already violate the proposed tail bound
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Critical

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}


open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.AmplitudeSearch.InterruptMin
open Qatlib.Concepts.SearchStopping.UnknownCount

variable {I : Type*} [Fintype I] [DecidableEq I]
open Optimal

variable {A : Finset I}


private theorem lower (hn : Fintype.card I = 2^20) (ha : A.card = 1)
    {m : ℕ} (hm : 0 < m) {p : ℝ}
    (hp : (p-1/2)*(4*(m:ℝ)*Real.sin (2*sample)) ≤ Real.sin (4*m*sample)) :
    p ≤ CheckedFailure A m := by
  have hs : 0 < Real.sin (2*sample) := by linarith [scale.1]
  rw [(failed hn ha _ hm).1,add_comm,← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  exact hp

private theorem arc {x u : ℝ} (hl : 0 ≤ pi-x) (hu : pi-x ≤ u) :
    pi-x-u^3/6 ≤ Real.sin x := by
  have he := Real.sin_ge_sub_cube hl
  rw [Real.sin_pi_sub] at he
  linarith only [he,pow_le_pow_left₀ hl hu 3]

theorem three (hn : Fintype.card I = 2^20) (ha : A.card = 1) :
    0.659 ≤ CheckedFailure A 591 ∧ 0.565 ≤ CheckedFailure A 709 ∧
      0.472 ≤ CheckedFailure A 851 := by
  have h₁ := sample_angle.1
  have h₂ := sample_angle.2
  have h₃ := Real.pi_gt_d6
  have h₄ := Real.pi_lt_d6
  have h₅ := scale.1
  have h₆ := scale.2
  refine ⟨lower hn ha (by decide) ?_,lower hn ha (by decide) ?_,lower hn ha (by decide) ?_⟩
  · push_cast
    apply le_trans _ (arc (u := 0.834) (by linarith) (by linarith))
    linarith
  · push_cast
    apply le_trans _ (arc (u := 0.373) (by linarith) (by linarith))
    linarith
  · push_cast
    have hs := Real.le_sin (x := pi-4*851*sample) (by linarith)
    rw [Real.sin_pi_sub] at hs
    apply le_trans _ hs
    linarith only [h₃,h₂,h₅]

/-- Fresh random choices after reaching exponent 35. -/
def tailSize (n : ℕ) := widths (35+n)

/-- Only four attempts are accounted for, stopping earlier at success.
This lower bound uses the probabilities of reaching the attempts. -/
theorem four (hn : Fintype.card I = 2^20) (ha : A.card = 1) :
    775 < ∑ k ∈ Finset.range 4, RetryReach A tailSize k * MeanQueries I (tailSize k) := by
  have h₁ : tailSize 0 = 591 := windows.1
  have h₂ : tailSize 1 = 709 := windows.2.1
  have h₃ : tailSize 2 = 851 := windows.2.2.1
  have h₄ : tailSize 3 = 1021 := windows.2.2.2
  have hq (m : ℕ) (hm : 0 < m) := (failed hn ha m hm).2
  simp only [Finset.sum_range_succ,RetryReach,Finset.prod_range_succ,Finset.prod_range_zero,
    Finset.sum_range_zero,one_mul,zero_add,h₁,h₂,h₃,h₄,
    hq 591 (by decide),hq 709 (by decide),hq 851 (by decide),hq 1021 (by decide)]
  push_cast
  obtain ⟨ha',hb',hc'⟩ := three hn ha
  have h₂' := mul_le_mul ha' hb' (by norm_num) (by linarith)
  have h₃' := mul_le_mul h₂' hc' (by norm_num) (by linarith)
  linarith only [ha',h₂',h₃']

end Qatlib.Papers.QSearchBoyer98.MainResults.Critical
