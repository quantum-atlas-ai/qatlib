/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Armillary26.Instances.Routed

/-!
# The routed code on 137 angular stations

[ZhangArmillary2026], Supplementary Information, Tables S1 and S3,
specifies six pairs of matchings on twelve groups. Reading these permutations,
modular station shifts and retained groups produces a concrete routing instance.
The proposed pairings of data blocks are checked against these actual routes.
-/

@[expose] public section
set_option autoImplicit false
open Qatlib.Papers.Armillary26.Instances

namespace Qatlib.Papers.Armillary26.Instances

/-- Matching permutations and shifts from Table S3, with station arithmetic modulo 137. -/
def route137 : ArmParam 137 3 := by
  let permFromTables137 {q : ℕ} (f g : Vector (Fin q) q)
      (h : ∀ i, g.get (f.get i) = i ∧ f.get (g.get i) = i) : Equiv.Perm (Fin q) :=
    ⟨f.get, g.get, fun i => (h i).1, fun i => (h i).2⟩
  let perm137x012 : Equiv.Perm (Fin 3) :=
    permFromTables137 #v[0, 1, 2] #v[0, 1, 2] (by decide)
  let perm137x021 : Equiv.Perm (Fin 3) :=
    permFromTables137 #v[0, 2, 1] #v[0, 2, 1] (by decide)
  let perm137x102 : Equiv.Perm (Fin 3) :=
    permFromTables137 #v[1, 0, 2] #v[1, 0, 2] (by decide)
  let perm137x120 : Equiv.Perm (Fin 3) :=
    permFromTables137 #v[1, 2, 0] #v[2, 0, 1] (by decide)
  let perm137x201 : Equiv.Perm (Fin 3) :=
    permFromTables137 #v[2, 0, 1] #v[1, 2, 0] (by decide)
  let perm137x210 : Equiv.Perm (Fin 3) :=
    permFromTables137 #v[2, 1, 0] #v[2, 1, 0] (by decide)
  let channels137 : Vector (Vector (Equiv.Perm (Fin 3)) 6) 12 :=
    #v[
      #v[perm137x120, perm137x201, perm137x102, perm137x120, perm137x012, perm137x021],
      #v[perm137x102, perm137x102, perm137x012, perm137x120, perm137x021, perm137x021],
      #v[perm137x102, perm137x012, perm137x120, perm137x021, perm137x021, perm137x012],
      #v[perm137x021, perm137x120, perm137x120, perm137x120, perm137x201, perm137x210],
      #v[perm137x012, perm137x201, perm137x120, perm137x012, perm137x102, perm137x021],
      #v[perm137x210, perm137x120, perm137x201, perm137x021, perm137x021, perm137x120],
      #v[perm137x120, perm137x201, perm137x021, perm137x021, perm137x120, perm137x012],
      #v[perm137x201, perm137x201, perm137x201, perm137x021, perm137x102, perm137x012],
      #v[perm137x102, perm137x102, perm137x021, perm137x012, perm137x021, perm137x021],
      #v[perm137x102, perm137x201, perm137x102, perm137x201, perm137x021, perm137x012],
      #v[perm137x021, perm137x201, perm137x201, perm137x201, perm137x210, perm137x102],
      #v[perm137x210, perm137x021, perm137x102, perm137x102, perm137x102, perm137x102]]
  let shifts137 : Vector (Vector (ℤ) 6) 12 :=
    #v[
      #v[3, -1, -4, -4, 1, 3],
      #v[4, -3, -4, 2, -4, 2],
      #v[-2, -3, -1, -3, 4, 0],
      #v[-1, -1, -3, 4, -2, -2],
      #v[1, 4, -3, -4, -2, 3],
      #v[-3, -4, -4, -3, -2, 0],
      #v[2, -1, -4, -3, 1, -3],
      #v[-3, 2, -3, -4, -2, 0],
      #v[3, -3, -4, -4, 1, 0],
      #v[-2, 0, -4, -3, 1, -3],
      #v[1, -3, -4, -1, -4, 1],
      #v[-4, 1, -1, 2, 3, -3]]
  exact {
  hp := by decide
  hq := by decide
  perm a h := (channels137.get ((ZMod.finEquiv 12).symm a)).get h
  shift a h _ := ((shifts137.get ((ZMod.finEquiv 12).symm a)).get h) }

/-- Ordered retained X-check groups in the 137-station instance of Table S1. -/
def xGroups137 : Fin 3 → Fin 12 := (#v[8, 0, 4] : Vector (Fin 12) 3).get

/-- Ordered retained Z-check groups in the 137-station instance of Table S1. -/
def zGroups137 : Fin 3 → Fin 12 := (#v[2, 6, 10] : Vector (Fin 12) 3).get

/-- Candidate pairing of columns used to certify the static and ordered cancellations. -/
def pair137 (x z : Fin 3) (b : Fin 12) : Fin 12 :=
  (((#v[
    #v[#v[9, 10, 6, 4, 3, 7, 2, 5, 11, 0, 1, 8], #v[1, 0, 11, 8, 9, 10, 7, 6, 3, 4, 5, 2], #v[5, 4, 3, 2, 1, 0, 10, 11, 9, 8, 6, 7]],
    #v[#v[1, 0, 11, 8, 9, 10, 7, 6, 3, 4, 5, 2], #v[5, 4, 3, 2, 1, 0, 10, 11, 9, 8, 6, 7], #v[6, 8, 9, 7, 5, 4, 0, 3, 1, 2, 11, 10]],
    #v[#v[5, 4, 3, 2, 1, 0, 10, 11, 9, 8, 6, 7], #v[6, 8, 9, 7, 5, 4, 0, 3, 1, 2, 11, 10], #v[11, 2, 1, 10, 6, 8, 4, 9, 5, 7, 3, 0]]] : Vector (Vector (Vector (Fin 12) 12) 3) 3).get x).get z).get b

/-- Kernel-checked pairing involution, channel and station equations, and visit order
for the actual tables, across all retained group pairs. -/
theorem route137_paired : ShiftPair route137 xGroups137 zGroups137 pair137 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change ∀ x z b, pair137 x z (pair137 x z b) = b
    decide
  · decide
  · have he : ∀ (x z : Fin 3) (b : Fin 12) (j : Fin 3),
        ((armChannel route137 (xGroups137 x) (pair137 x z b) * (armChannel route137 (xGroups137 x) b)⁻¹) j) =
        ((armChannel route137 (zGroups137 z) (pair137 x z b) * (armChannel route137 (zGroups137 z) b)⁻¹) j) := by
      decide +kernel
    intro x z b
    exact Equiv.ext (he x z b)
  · decide +kernel
  · decide

end Qatlib.Papers.Armillary26.Instances
