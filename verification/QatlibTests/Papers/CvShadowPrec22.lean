/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.CvShadowPrec22.TensorMoments

@[expose] public section

/-!
# Finite multimode shadow moment consumer

The consumer uses the joint POVM and both tensor-snapshot moment
identities from the finite model.
-/

set_option autoImplicit false

namespace QatlibTests.Papers.CvShadowPrec22

open Qatlib.Papers.CvShadowPrec22.TensorMoments

/-- Consume the complete finite tensor-moment law. -/
theorem consumes_tensor_moments : TensorMomentLaw := tensor_moment_law

end QatlibTests.Papers.CvShadowPrec22
