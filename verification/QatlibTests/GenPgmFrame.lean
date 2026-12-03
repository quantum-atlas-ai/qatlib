/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GenHidShift05.ShiftPgm.PgmFrame

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.GenPgmFrame

open Qatlib.Papers.GenHidShift05

/-- Consume the complete squared row norms and nonzero unitary-completion requirement. -/
theorem consumes_source_frame : SourceFrameRows := source_frame_rows

/-- Consume the literal Eq. (23) scale discrepancy on the actual zero-frequency block. -/
theorem consumes_printed_scale : PrintedFrameScale := printed_frame_scale

end QatlibTests.GenPgmFrame
