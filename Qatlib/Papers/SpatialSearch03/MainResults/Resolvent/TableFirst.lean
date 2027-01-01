/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.TableRounding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Certified first moments in Table I for dimensions three to ten

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

/-- At dimension 3 the first integral lies strictly within half a last-place
unit of the value 0.253 printed in Table I. -/
theorem table_first_3 : |continuum 3 - 0.253| < 0.0005 := by
  have h := first_table_test (a:=253) (by decide : 3 ≤ 3)
    (by decide : 0 < 48) (by decide : 0 < 1000) (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- At dimension 4 the first integral lies strictly within half a last-place
unit of the value 0.155 printed in Table I. -/
theorem table_first_4 : |continuum 4 - 0.155| < 0.0005 := by
  have h := first_table_test (a:=155) (by decide : 3 ≤ 4)
    (by decide : 0 < 16) (by decide : 0 < 1000) (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- At dimension 5 the first integral lies strictly within half a last-place
unit of the value 0.116 printed in Table I. -/
theorem table_first_5 : |continuum 5 - 0.116| < 0.0005 := by
  have h := first_table_test (a:=116) (by decide : 3 ≤ 5)
    (by decide : 0 < 16) (by decide : 0 < 1000) (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- At dimension 6 the first integral lies strictly within half a last-place
unit of the value 0.0931 printed in Table I. -/
theorem table_first_6 : |continuum 6 - 0.0931| < 0.00005 := by
  have h := first_table_test (a:=931) (by decide : 3 ≤ 6)
    (by decide : 0 < 16) (by decide : 0 < 10000) (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- At dimension 7 the first integral lies strictly within half a last-place
unit of the value 0.0781 printed in Table I. -/
theorem table_first_7 : |continuum 7 - 0.0781| < 0.00005 := by
  have h := first_table_test (a:=781) (by decide : 3 ≤ 7)
    (by decide : 0 < 12) (by decide : 0 < 10000) (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- At dimension 8 the first integral lies strictly within half a last-place
unit of the value 0.0674 printed in Table I. -/
theorem table_first_8 : |continuum 8 - 0.0674| < 0.00005 := by
  have h := first_table_test (a:=674) (by decide : 3 ≤ 8)
    (by decide : 0 < 12) (by decide : 0 < 10000) (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- At dimension 9 the first integral lies strictly within half a last-place
unit of the value 0.0593 printed in Table I. -/
theorem table_first_9 : |continuum 9 - 0.0593| < 0.00005 := by
  have h := first_table_test (a:=593) (by decide : 3 ≤ 9)
    (by decide : 0 < 12) (by decide : 0 < 10000) (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- At dimension 10 the first integral lies strictly within half a last-place
unit of the value 0.0530 printed in Table I. -/
theorem table_first_10 : |continuum 10 - 0.0530| < 0.00005 := by
  have h := first_table_test (a:=530) (by decide : 3 ≤ 10)
    (by decide : 0 < 12) (by decide : 0 < 10000) (by decide +kernel)
  norm_num at h ⊢
  exact h

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
