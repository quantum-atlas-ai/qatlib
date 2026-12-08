/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.NoisyDepthSh24.ZeroDepth

/-!
# Ordinary consumers of the depth-zero noisy Pauli model
-/

@[expose] public noncomputable section
namespace QatlibTests.NoisyDepthSh24

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.NoisyDepthSh24.ZeroDepth

set_option autoImplicit false
set_option warningAsError true

/-- Consume the complete moment statement after an ordinary source import. -/
theorem consume_zero : ZeroDepthLaw := verified_zero_depth

/-- Consume the two fixed physical input variances. -/
theorem variance_example :
    (zeroRecord (1/2) 1 (by norm_num) (by norm_num) (by norm_num)).variance (zeroScore (1/2)) = 11 ∧
    (zeroRecord (1/2) 0 (by norm_num) (by norm_num) (by norm_num)).variance (zeroScore (1/2)) = 12 :=
  variance_witness

end QatlibTests.NoisyDepthSh24
end
