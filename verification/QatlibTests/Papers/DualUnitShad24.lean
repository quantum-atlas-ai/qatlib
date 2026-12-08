module

public import Qatlib.Papers.DualUnitShad24.SupportTransfer

/-!
# Ordinary consumption of the dual-unitary support matrix

An ordinary import exposes the exact four support columns of the dual-unitary
transition matrix.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.DualUnitShad24.SupportTransfer

namespace QatlibTests.Papers.DualUnitShad24

/-- Consume all four input columns of the exact support-transfer calculation. -/
theorem twirled_transfer_columns :
    transferColumns =
      [[(1,0), (0,0), (0,0), (0,0)],
       [(0,0), (0,0), (1,-2/3), (0,2/3)],
       [(0,0), (1,-2/3), (0,0), (0,2/3)],
       [(0,0), (0,2/9), (0,2/9), (1,-4/9)]] :=
  dual_unitary_transfer_columns

end QatlibTests.Papers.DualUnitShad24
