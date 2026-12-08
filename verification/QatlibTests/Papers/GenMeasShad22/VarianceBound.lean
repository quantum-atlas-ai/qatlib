/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.GenMeasShad22.OctahedronGram.VarianceBound

/-! # Consumer of the physical octahedron variance and sampling contract -/

@[expose] public noncomputable section
namespace QatlibTests.GenMeasShad22.VarianceBound

open Qatlib.Papers.GenMeasShad22.OctahedronGram.VarianceBound

set_option autoImplicit false

/-- Use the six-outcome model for variance and simultaneous sample estimates. -/
theorem consume_octahedral_sampling : OctahedralSampling :=
  octahedral_sampling

end QatlibTests.GenMeasShad22.VarianceBound
