/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.CrouzeixLS26.AccessLower.CoordinateFiber
public import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
namespace QatlibTests.OQAccessCoordinate

/-- The canonical coordinate fiber is definitionally the exact pinned Frozen frame. -/
theorem encodingFiber_fixed {J I : Type*} [DecidableEq J] [DecidableEq I] (j : J) :
    Qatlib.Papers.CrouzeixLS26.AccessLower.Coordinate.encodingFiber (I := I) j = Qatlib.Concepts.BlockEncoding.EncodingCore.encodingFiber (I := I) j := rfl

/-- The joint coordinate fiber preserves the exact pinned Frozen convention. -/
theorem jointEncodingFiber_fixed {J K I : Type*} [DecidableEq J] [DecidableEq K] [DecidableEq I] (j : J) (k : K) :
    Qatlib.Papers.CrouzeixLS26.AccessLower.Coordinate.jointEncodingFiber (I := I) j k = Qatlib.Concepts.BlockEncoding.EncodingCore.jointEncodingFiber (I := I) j k := rfl

end QatlibTests.OQAccessCoordinate
