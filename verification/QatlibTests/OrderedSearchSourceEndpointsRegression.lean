/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.OrderedSearch06.SdpForm.SourceEndpoints
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Papers.OrderedSearch06.LaurentDefs
open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Papers.OrderedSearch06.SdpForm

example : PaperSDP 1 0 := by
  apply (paper_sdp_iff_integer_laurent 1 0).2
  refine ⟨fun _ j => if j = 0 then 1 else 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t j
    simp
  · intro t j hj
    have h : j ≠ 0 := by omega
    simp [h]
  · intro j
    by_cases hj : j = 0
    · subst j
      norm_num [paperHermite]
    · have h : ¬ |j| < 1 := by
        rw [← Int.natCast_natAbs]
        omega
      simp [paperHermite, hj, h]
  · intro j
    rfl
  · intro t ht
    simp
  · intro t ht
    simp at ht
  · intro t ht
    constructor <;> intro z hz <;> norm_num [paperLaurent]

example : ¬ PaperSDP 2 0 := by
  intro h
  obtain ⟨q, _, _, hstart, hend, _, _, _⟩ := (paper_sdp_iff_integer_laurent 2 0).1 h
  have h := (hstart 1).symm.trans (hend 1)
  norm_num [paperHermite] at h

#check invariant_algorithm_iff_paper_sdp
#check paper_sdp_iff_exact_feasible
