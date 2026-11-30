/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.EttingerHSP04.MainResults.ExactReadout

set_option warningAsError true

open Qatlib.Papers.EttingerHSP04.MainResults
open Qatlib.Papers.EttingerHSP04.MainResults
open Qatlib.Foundations.PureStateMath

example : readoutQueryCount 4 11 = 99 := by decide

example :
    ∃ x : Fin 4 → ℝ, (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
      ∀ i : Fin 4, (∑ p, ‖amplifiedOne x (Ket (i, ())) p‖ ^ 2) =
        if i.val.testBit 1 then 1 else 0 := by
  apply exists_exact_readout (Ω := Unit) (by decide : 4 ≤ 4) (fun i => Ket (i, ()))
  · exact fun i => normalized_ket (i, ())
  · intro i
    have h := outcomeProb_of_supported (ψ := Ket (i, ())) i (normalized_ket (i, ()))
      (by rintro ⟨j, u⟩ hj; simp [Ket, hj])
    change 1 - ((4 : ℕ) : ℝ)⁻¹ ^ 2 ≤ outcomeProb (Ket (i, ())) i
    rw [h]
    norm_num
