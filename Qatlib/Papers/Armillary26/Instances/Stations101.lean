/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Armillary26.Instances.Routed

/-!
# The routed code on 101 angular stations

[ZhangArmillary2026], Supplementary Information, Tables S1 and S2,
specifies six pairs of matchings on twelve groups. Reading these permutations,
modular station shifts and retained groups produces a concrete routing instance.
The proposed pairings of data blocks are checked against these actual routes.
-/

@[expose] public section
set_option autoImplicit false
open Qatlib.Papers.Armillary26.Instances

namespace Qatlib.Papers.Armillary26.Instances

/-- Matching permutations and shifts from Table S2, with station arithmetic modulo 101. -/
def route101 : ArmParam 101 3 := by
  let permFromTables101 {q : ℕ} (f g : Vector (Fin q) q)
      (h : ∀ i, g.get (f.get i) = i ∧ f.get (g.get i) = i) : Equiv.Perm (Fin q) :=
    ⟨f.get, g.get, fun i => (h i).1, fun i => (h i).2⟩
  let perm101x012 : Equiv.Perm (Fin 3) :=
    permFromTables101 #v[0, 1, 2] #v[0, 1, 2] (by decide)
  let perm101x021 : Equiv.Perm (Fin 3) :=
    permFromTables101 #v[0, 2, 1] #v[0, 2, 1] (by decide)
  let perm101x102 : Equiv.Perm (Fin 3) :=
    permFromTables101 #v[1, 0, 2] #v[1, 0, 2] (by decide)
  let perm101x120 : Equiv.Perm (Fin 3) :=
    permFromTables101 #v[1, 2, 0] #v[2, 0, 1] (by decide)
  let perm101x201 : Equiv.Perm (Fin 3) :=
    permFromTables101 #v[2, 0, 1] #v[1, 2, 0] (by decide)
  let perm101x210 : Equiv.Perm (Fin 3) :=
    permFromTables101 #v[2, 1, 0] #v[2, 1, 0] (by decide)
  let channels101 : Vector (Vector (Equiv.Perm (Fin 3)) 6) 12 :=
    #v[
      #v[perm101x021, perm101x021, perm101x021, perm101x210, perm101x012, perm101x120],
      #v[perm101x201, perm101x210, perm101x210, perm101x210, perm101x120, perm101x120],
      #v[perm101x201, perm101x012, perm101x210, perm101x021, perm101x102, perm101x012],
      #v[perm101x120, perm101x120, perm101x012, perm101x120, perm101x210, perm101x021],
      #v[perm101x102, perm101x021, perm101x102, perm101x210, perm101x012, perm101x102],
      #v[perm101x012, perm101x120, perm101x210, perm101x102, perm101x021, perm101x120],
      #v[perm101x120, perm101x012, perm101x012, perm101x201, perm101x102, perm101x012],
      #v[perm101x210, perm101x021, perm101x201, perm101x201, perm101x012, perm101x012],
      #v[perm101x102, perm101x021, perm101x201, perm101x021, perm101x120, perm101x012],
      #v[perm101x012, perm101x102, perm101x021, perm101x201, perm101x012, perm101x012],
      #v[perm101x012, perm101x012, perm101x210, perm101x021, perm101x012, perm101x120],
      #v[perm101x021, perm101x120, perm101x021, perm101x012, perm101x201, perm101x021]]
  let shifts101 : Vector (Vector (ℤ) 6) 12 :=
    #v[
      #v[1, 1, 2, 1, 3, -1],
      #v[0, 3, 1, 4, -2, -2],
      #v[-1, 0, 4, 2, -1, 2],
      #v[4, 0, -1, -2, -2, 0],
      #v[-1, 2, 2, 0, 0, -1],
      #v[-2, -2, 0, -1, 0, 3],
      #v[1, 0, 0, 4, 0, 1],
      #v[2, 1, 4, 1, 3, -1],
      #v[2, 1, 3, -1, 3, -1],
      #v[2, 4, -1, -1, 3, -2],
      #v[-1, -2, 3, 4, -2, 0],
      #v[2, 2, 1, 2, 4, -2]]
  exact {
  hp := by decide
  hq := by decide
  perm a h := (channels101.get ((ZMod.finEquiv 12).symm a)).get h
  shift a h _ := ((shifts101.get ((ZMod.finEquiv 12).symm a)).get h) }

/-- Ordered retained X-check groups in the 101-station instance of Table S1. -/
def xGroups101 : Fin 3 → Fin 12 := (#v[4, 0, 8] : Vector (Fin 12) 3).get

/-- Ordered retained Z-check groups in the 101-station instance of Table S1. -/
def zGroups101 : Fin 3 → Fin 12 := (#v[6, 2, 10] : Vector (Fin 12) 3).get

/-- Candidate pairing of columns used to certify the static and ordered cancellations. -/
def pair101 (x z : Fin 3) (b : Fin 12) : Fin 12 :=
  (((#v[
    #v[#v[7, 11, 8, 6, 5, 4, 3, 0, 2, 10, 9, 1], #v[5, 4, 3, 2, 1, 0, 10, 9, 11, 7, 6, 8], #v[1, 0, 10, 11, 8, 9, 7, 6, 4, 5, 2, 3]],
    #v[#v[5, 4, 3, 2, 1, 0, 10, 9, 11, 7, 6, 8], #v[1, 0, 10, 11, 8, 9, 7, 6, 4, 5, 2, 3], #v[8, 9, 7, 4, 3, 6, 5, 2, 0, 1, 11, 10]],
    #v[#v[1, 0, 10, 11, 8, 9, 7, 6, 4, 5, 2, 3], #v[8, 9, 7, 4, 3, 6, 5, 2, 0, 1, 11, 10], #v[3, 6, 5, 0, 10, 2, 1, 11, 9, 8, 4, 7]]] : Vector (Vector (Vector (Fin 12) 12) 3) 3).get x).get z).get b

/-- Kernel-checked pairing involution, channel and station equations, and visit order
for the actual tables, across all retained group pairs. -/
theorem route101_paired : ShiftPair route101 xGroups101 zGroups101 pair101 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change ∀ x z b, pair101 x z (pair101 x z b) = b
    decide
  · decide
  · have he : ∀ (x z : Fin 3) (b : Fin 12) (j : Fin 3),
        ((armChannel route101 (xGroups101 x) (pair101 x z b) * (armChannel route101 (xGroups101 x) b)⁻¹) j) =
        ((armChannel route101 (zGroups101 z) (pair101 x z b) * (armChannel route101 (zGroups101 z) b)⁻¹) j) := by
      decide +kernel
    intro x z b
    exact Equiv.ext (he x z b)
  · decide +kernel
  · decide

end Qatlib.Papers.Armillary26.Instances
