/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.Direction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A finite one-million-bit witness for the uniform-layer failure

The temperature convention is Eq. (31) of [FarhiGoldstoneGutmann2002].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal

open Finset Filter Real
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {l s w : ℝ}

open Annealing

/-- A concrete layer in the narrow region left of the upper minimizer. -/
theorem million_strip :
    0 < (1000004:ℝ)*point true-675675 ∧
      (1000004:ℝ)*point true-675675 < 0.04 := by
  obtain ⟨hl,hu⟩ := abs_le.mp (point_close true)
  norm_num [anchor] at hl hu
  constructor <;> linarith only [hl,hu]

/-- The sign test fails at this actual finite layer under the specified
one-bit proposals. It fails for every string in the given layer. -/
theorem million_direction :
    slope transition (fraction 1000004 675675) < 0 ∧
    (∃ z : Bits 1000004, hammingWeight z = 675675) ∧
    ∀ z : Bits 1000004, hammingWeight z = 675675 →
      move transition_pos z 675676 < move transition_pos z 675674 := by
  have hs : 1000004*(point true-fraction 1000004 675675) < 0.04 := by
    rw [fraction]
    norm_num
    linarith only [million_strip.2]
  have hu : fraction 1000004 675675 < point true := by
    norm_num [fraction]
    linarith only [million_strip.1]
  have hr := strip (by decide : 0 < 1000004) (by decide : 0 < 675675)
    (by norm_num [fraction]) hu (by simpa using hs)
  refine ⟨hr.1,exists_string (by decide),?_⟩
  intro z hz
  exact (move_up transition_pos z hz (by decide)).trans_lt
    (hr.2.trans_eq (move_down transition_pos z hz (by decide)).symm)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal
