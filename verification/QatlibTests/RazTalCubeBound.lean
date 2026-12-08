/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BQPvsPHRaz18.OracleSep.CubeBound

@[expose] public section

/-! Ordinary consumer for the sign-cube estimate with the report's actual coordinate index. -/

namespace QatlibTests.RazTalCubeBound

open scoped BigOperators
open Qatlib.Papers.BQPvsPHRaz18.OracleSep.SourceModel
open Qatlib.Papers.BQPvsPHRaz18.OracleSep

set_option autoImplicit false
set_option warningAsError true

/-- Claim 5.1 applied to a real multilinear score on the actual `2N` coordinates. -/
theorem source_cube_bound (n : ℕ) (c : Finset (PIdx n) → ℝ)
    (h : ∀ b : PIdx n → Bool, |mlextOfCoeff c (fun i => signVal (b i))| ≤ 1)
    (z : PIdx n → ℝ) :
    |mlextOfCoeff c z| ≤ ∏ i, max 1 |z i| :=
  multilinear_cube_bound c h z

end QatlibTests.RazTalCubeBound
