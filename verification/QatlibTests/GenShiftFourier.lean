/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GenHidShift05.ShiftPgm.FourierTarget

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.GenShiftFourier

open Qatlib.Papers.GenHidShift05.ShiftPgm.FourierTarget

/-- Consume the full actual Eq. (6) formula with the uniform block marginal. -/
theorem consumes_source_fourier : SourceFourierBlocks := source_fourier_blocks

/-- Consume both fibre cases and the true matrix-sum expansion of the queried states. -/
theorem consumes_matrix_fibres : SourceMatrixFibres := source_matrix_fibres

end QatlibTests.GenShiftFourier
