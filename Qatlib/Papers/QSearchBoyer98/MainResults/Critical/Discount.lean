/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Critical.Reserve
public import Qatlib.Concepts.Search.Amplitude.SearchStopping.UnknownCount.SearchSourceFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The failure probability at a real-width sampling window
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


variable {θ : ℝ}

/-- Ceiling the window preserves the upper envelope on failure. -/
theorem discount (hN : 0 < Fintype.card I) (A : Finset I)
    (hd : Real.sin θ ^ 2 = (A.card:ℝ) / Fintype.card I)
    (hs : 0 < Real.sin (2*θ)) {w : ℝ} (hw : 0 < w) :
    let m := ⌈w⌉₊
    let x := w * Real.sin (2*θ)
    0 ≤ CheckedFailure A m ∧ CheckedFailure A m ≤ 1 ∧
      4*x*CheckedFailure A m ≤ 2*x+1 ∧
        MeanQueries I m ≤ w/2 := by
  let m := ⌈w⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr hw
  obtain ⟨ha,hb,hc,_⟩ := search_checked_random_attempt hN A m hm
  obtain ⟨hf,hg,_⟩ := search_randomized_angle hN A θ hd hs m hm
  refine ⟨hc.2,by linarith only [hb,hc.1],?_,?_⟩
  · have hlo : 0 < 4*w*Real.sin (2*θ) := by positivity
    have hup : 4*w*Real.sin (2*θ) ≤ 4*(m:ℝ)*Real.sin (2*θ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.le_ceil w) (by norm_num)) hs.le
    have he := (div_le_div_of_nonneg_right (Real.sin_le_one (4*m*θ))
      (hlo.le.trans hup)).trans (one_div_le_one_div_of_le hlo hup)
    rw [le_div_iff₀ hlo] at he
    change 4*(w*Real.sin (2*θ))*CheckedFailure A m ≤ _
    rw [hb,ha,hf]
    linarith only [he]
  · change MeanQueries I m ≤ _
    rw [hg]
    have ht : (m:ℝ) < w+1 := Nat.ceil_lt_add_one hw.le
    linarith

/-- Budget for an actual round, scaled by the sine of the doubled angle. -/
theorem round (hN : 0 < Fintype.card I) (A : Finset I)
    (hd : Real.sin θ ^ 2 = (A.card:ℝ) / Fintype.card I)
    (hs : 0 < Real.sin (2*θ)) (hc : 1 / Real.sin (2*θ) ≤ sqrt (Fintype.card I))
    (s : ℕ) :
    let w := SourceWidths (Fintype.card I) (6/5)
    let m := SourceSizes (Fintype.card I) (6/5) s
    MeanQueries I m * Real.sin (2*θ) +
      CheckedFailure A m * reserve (w (s+1) * Real.sin (2*θ)) ≤
        reserve (w s * Real.sin (2*θ)) := by
  let w := SourceWidths (Fintype.card I) (6/5)
  have hw : 0 < w s := by
    dsimp [w]
    rw [(search_source_schedule_laws _ hN (6/5) (by norm_num)).1]
    positivity
  obtain ⟨hp,hu,hb,hq⟩ := discount hN A hd hs hw
  have he : w (s+1)*Real.sin (2*θ) =
      min (6/5*(w s*Real.sin (2*θ))) (sqrt (Fintype.card I)*Real.sin (2*θ)) := by
    rw [show w (s+1) = min (6/5*w s) (sqrt (Fintype.card I)) by rfl,
      min_mul_of_nonneg _ _ hs.le,mul_assoc]
  have hl : min (6/5*(w s*Real.sin (2*θ))) 1 ≤ w (s+1)*Real.sin (2*θ) := by
    rw [he]
    exact min_le_min le_rfl ((div_le_iff₀ hs).mp hc)
  have hh : w (s+1)*Real.sin (2*θ) ≤ 6/5*(w s*Real.sin (2*θ)) := by
    rw [he]
    exact min_le_left _ _
  apply le_trans _ (step (mul_pos hw hs) hl hh hp hu hb)
  exact add_le_add_left ((mul_le_mul_of_nonneg_right hq hs.le).trans_eq
    (div_mul_eq_mul_div _ _ _)) _

end Qatlib.Papers.QSearchBoyer98.MainResults.Critical
