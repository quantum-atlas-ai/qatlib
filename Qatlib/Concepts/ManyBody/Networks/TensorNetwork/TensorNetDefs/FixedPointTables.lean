/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.ManyBody.Networks.MpsAdaptation.MpsTransfer.TensorNetworkCoreDefs
public import Init.Data.BitVec.Basic

/-!
# Fixed-point coefficient tables for tensor networks

For a given graph and leg dimensions, each complex entry is represented by two signed
two's-complement words of a common width. A shared fractional precision determines their
dyadic scale. The payload size counts the coefficient bits, excluding the graph, dimensions
and encoding parameters.
-/

@[expose] public section

namespace Qatlib.Concepts.TensorNetwork.TensorNetDefs

open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open scoped BigOperators

/-- The signed dyadic value specified by a two's-complement word and a fractional width. -/
def fixedPointValue {w : ℕ} (fractional : ℕ) (word : BitVec w) : ℚ :=
  (word.toInt : ℚ) / (2 ^ fractional)

/-- A finite bit description of all vertex coefficient tables on the given network geometry. -/
abbrev FixedPointTables (N : TensorNet) (w : ℕ) :=
  (v : Fin N.nv) → ((h : {h : Fin N.nh // N.site h = v}) → Fin (N.dims h.val)) →
    BitVec w × BitVec w

/-- Replace the coefficient tables by the decoded real and imaginary dyadic coordinates. -/
noncomputable def decodeFixedPoint {N : TensorNet} {w : ℕ} (fractional : ℕ)
    (tables : FixedPointTables N w) : TensorNet :=
  { N with tensor := fun v x =>
      ⟨(fixedPointValue fractional (tables v x).1 : ℝ),
        (fixedPointValue fractional (tables v x).2 : ℝ)⟩ }

/-- The exact number of bits in the dense coefficient payload, counting both coordinates. -/
def coefficientBitCount (N : TensorNet) (w : ℕ) : ℕ :=
  ∑ v : Fin N.nv, 2 * w * ∏ h : {h : Fin N.nh // N.site h = v}, N.dims h.val

/-- The decoded table has the prescribed dyadic real and imaginary parts at every entry. -/
theorem decode_fixed_point_entry {N : TensorNet} {w : ℕ} (fractional : ℕ)
    (tables : FixedPointTables N w) (v : Fin N.nv)
    (x : (h : {h : Fin N.nh // N.site h = v}) → Fin (N.dims h.val)) :
    ((decodeFixedPoint fractional tables).tensor v x).re =
        (fixedPointValue fractional (tables v x).1 : ℝ) ∧
      ((decodeFixedPoint fractional tables).tensor v x).im =
        (fixedPointValue fractional (tables v x).2 : ℝ) :=
  ⟨rfl, rfl⟩

/-- Decoding the entries preserves all internal bond dimensions and their maximum. -/
theorem bond_dimension_decode_fixed_point {N : TensorNet} {w : ℕ} (fractional : ℕ)
    (tables : FixedPointTables N w) :
    netBondDimension (decodeFixedPoint fractional tables) = netBondDimension N := rfl

end Qatlib.Concepts.TensorNetwork.TensorNetDefs
