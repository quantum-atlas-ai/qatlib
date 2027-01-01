/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.TableRounding
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.TableFive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The second column of angular integrals in Table I

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

/-- The fifth-dimensional second integral lies in a narrow interval
strictly excluding the printed value, without assigning a new rounded value. -/
theorem table_second_5 :
    0.01930 < continuumSecond 5 ∧ continuumSecond 5 < 0.01937 := by
  have h := second_table_range (a:=1930) (c:=1937) (by decide : 5 ≤ 5)
    (by decide : 0 < 80) (by decide : 0 < 100000) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- At dimension 6 the second integral lies strictly within half a last-place
unit of the value 0.0105 printed in Table I. -/
theorem table_second_6 : |continuumSecond 6 - 0.0105| < 0.00005 := by
  have h := second_table_test (a:=105) (by decide : 5 ≤ 6)
    (by decide : 0 < 24) (by decide : 0 < 10000) (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- At dimension 7 the second integral lies strictly within half a last-place
unit of the value 0.00697 printed in Table I. -/
theorem table_second_7 : |continuumSecond 7 - 0.00697| < 0.000005 := by
  have h := second_table_test (a:=697) (by decide : 5 ≤ 7)
    (by decide : 0 < 28) (by decide : 0 < 100000) (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- At dimension 8 the second integral lies strictly within half a last-place
unit of the value 0.00504 printed in Table I. -/
theorem table_second_8 : |continuumSecond 8 - 0.00504| < 0.000005 := by
  have h := second_table_test (a:=504) (by decide : 5 ≤ 8)
    (by decide : 0 < 48) (by decide : 0 < 100000) (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- At dimension 9 the second integral lies strictly within half a last-place
unit of the value 0.00383 printed in Table I. -/
theorem table_second_9 : |continuumSecond 9 - 0.00383| < 0.000005 := by
  have h := second_table_test (a:=383) (by decide : 5 ≤ 9)
    (by decide : 0 < 16) (by decide : 0 < 100000) (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- At dimension 10 the second integral lies strictly within half a last-place
unit of the value 0.00301 printed in Table I. -/
theorem table_second_10 : |continuumSecond 10 - 0.00301| < 0.000005 := by
  have h := second_table_test (a:=301) (by decide : 5 ≤ 10)
    (by decide : 0 < 12) (by decide : 0 < 100000) (by decide +kernel)
  norm_num at h ⊢
  exact h

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
