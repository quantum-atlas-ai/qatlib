/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.GenMeasShad22.OctahedronNoise
public import Qatlib.Papers.GenMeasShad22.OctahedronGram.MeasuredMoments

/-! # Ordinary consumers of the octahedron reconstruction contracts -/

@[expose] public noncomputable section
namespace QatlibTests.GenMeasShad22

open Qatlib.Papers.GenMeasShad22

set_option autoImplicit false

/-- Use the exact two-sided Gram inverse with the six physically normalized effects. -/
theorem consume_octahedral_inverse : OctahedronGram.OctahedralInverse :=
  OctahedronGram.octahedral_inverse

/-- Use the depolarized six-port reconstruction and its zero-contrast witness. -/
theorem consume_depolarized_octahedron : OctahedronNoise.DepolarizedOctahedron :=
  OctahedronNoise.depolarized_octahedron

open Qatlib.Concepts.ChannelTheory.Stinespring in
/-- Use the unbiased weighted trace pairing for arbitrary qubit inputs and observables. -/
theorem consume_observable_mean (ρ X : OctahedronGram.QubitOperator) :
    (∑ a : Fin 3, ∑ b : Bool, (ρ * OctahedronGram.octahedronEffect a b).trace *
      ((PauliShadow b a) * X).trace) = (ρ * X).trace :=
  OctahedronGram.mean_observable ρ X

/-- Consume the mean and variance of physical six-outcome measurements. -/
theorem consume_measured_moments : OctahedronGram.MeasuredMoments.OctahedralMoments :=
  OctahedronGram.MeasuredMoments.octahedral_moments

end QatlibTests.GenMeasShad22
