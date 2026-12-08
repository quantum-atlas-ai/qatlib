/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Armillary26.Instances.Routed

/-!
# The routed code on 181 angular stations

[ZhangArmillary2026], Supplementary Information, Tables S1 and S4,
specifies six pairs of matchings on twelve groups. Reading these permutations,
modular station shifts and retained groups produces a concrete routing instance.
The proposed pairings of data blocks are checked against these actual routes.
-/

@[expose] public section
set_option autoImplicit false
open Qatlib.Papers.Armillary26.Instances

namespace Qatlib.Papers.Armillary26.Instances

/-- Matching permutations and shifts from Table S4, with station arithmetic modulo 181. -/
def route181 : ArmParam 181 4 := by
  let permFromTables181 {q : ℕ} (f g : Vector (Fin q) q)
      (h : ∀ i, g.get (f.get i) = i ∧ f.get (g.get i) = i) : Equiv.Perm (Fin q) :=
    ⟨f.get, g.get, fun i => (h i).1, fun i => (h i).2⟩
  let perm181x0123 : Equiv.Perm (Fin 4) :=
    permFromTables181 #v[0, 1, 2, 3] #v[0, 1, 2, 3] (by decide)
  let perm181x0132 : Equiv.Perm (Fin 4) :=
    permFromTables181 #v[0, 1, 3, 2] #v[0, 1, 3, 2] (by decide)
  let perm181x0213 : Equiv.Perm (Fin 4) :=
    permFromTables181 #v[0, 2, 1, 3] #v[0, 2, 1, 3] (by decide)
  let perm181x0231 : Equiv.Perm (Fin 4) :=
    permFromTables181 #v[0, 2, 3, 1] #v[0, 3, 1, 2] (by decide)
  let perm181x1023 : Equiv.Perm (Fin 4) :=
    permFromTables181 #v[1, 0, 2, 3] #v[1, 0, 2, 3] (by decide)
  let perm181x1032 : Equiv.Perm (Fin 4) :=
    permFromTables181 #v[1, 0, 3, 2] #v[1, 0, 3, 2] (by decide)
  let perm181x1230 : Equiv.Perm (Fin 4) :=
    permFromTables181 #v[1, 2, 3, 0] #v[3, 0, 1, 2] (by decide)
  let perm181x1320 : Equiv.Perm (Fin 4) :=
    permFromTables181 #v[1, 3, 2, 0] #v[3, 0, 2, 1] (by decide)
  let perm181x2130 : Equiv.Perm (Fin 4) :=
    permFromTables181 #v[2, 1, 3, 0] #v[3, 1, 0, 2] (by decide)
  let perm181x2301 : Equiv.Perm (Fin 4) :=
    permFromTables181 #v[2, 3, 0, 1] #v[2, 3, 0, 1] (by decide)
  let perm181x2310 : Equiv.Perm (Fin 4) :=
    permFromTables181 #v[2, 3, 1, 0] #v[3, 2, 0, 1] (by decide)
  let perm181x3012 : Equiv.Perm (Fin 4) :=
    permFromTables181 #v[3, 0, 1, 2] #v[1, 2, 3, 0] (by decide)
  let perm181x3021 : Equiv.Perm (Fin 4) :=
    permFromTables181 #v[3, 0, 2, 1] #v[1, 3, 2, 0] (by decide)
  let perm181x3102 : Equiv.Perm (Fin 4) :=
    permFromTables181 #v[3, 1, 0, 2] #v[2, 1, 3, 0] (by decide)
  let perm181x3201 : Equiv.Perm (Fin 4) :=
    permFromTables181 #v[3, 2, 0, 1] #v[2, 3, 1, 0] (by decide)
  let channels181 : Vector (Vector (Equiv.Perm (Fin 4)) 6) 12 :=
    #v[
      #v[perm181x0123, perm181x0123, perm181x3012, perm181x0123, perm181x2301, perm181x1320],
      #v[perm181x0123, perm181x2130, perm181x0123, perm181x2301, perm181x0123, perm181x1032],
      #v[perm181x0123, perm181x0123, perm181x1230, perm181x0123, perm181x2310, perm181x3201],
      #v[perm181x3102, perm181x1230, perm181x3021, perm181x3012, perm181x3201, perm181x3012],
      #v[perm181x1230, perm181x0123, perm181x3012, perm181x1230, perm181x3012, perm181x2130],
      #v[perm181x0123, perm181x1320, perm181x0123, perm181x0123, perm181x3012, perm181x3201],
      #v[perm181x0123, perm181x0123, perm181x0123, perm181x3012, perm181x0213, perm181x1320],
      #v[perm181x3012, perm181x0123, perm181x2310, perm181x1230, perm181x1320, perm181x3021],
      #v[perm181x0123, perm181x3012, perm181x1230, perm181x0123, perm181x3021, perm181x0132],
      #v[perm181x0123, perm181x3201, perm181x0123, perm181x3021, perm181x1320, perm181x0231],
      #v[perm181x0123, perm181x0123, perm181x0213, perm181x1320, perm181x2301, perm181x0123],
      #v[perm181x0123, perm181x0123, perm181x0213, perm181x3012, perm181x1023, perm181x2301]]
  let shifts181 : Vector (Vector (Vector ℤ 4) 6) 12 :=
    #v[
      #v[#v[3, -1, 0, -2], #v[7, 5, -1, 7], #v[-3, 2, 1, -4], #v[5, 2, 3, 1], #v[5, 7, 7, 7], #v[0, -2, -4, 2]],
      #v[#v[5, 2, 7, 5], #v[-5, 0, -3, -6], #v[5, 4, 3, 5], #v[-3, -3, -1, -1], #v[6, 1, 7, -1], #v[0, 0, 0, 0]],
      #v[#v[2, 7, -3, 7], #v[7, 6, 7, 7], #v[-3, -3, -1, -1], #v[6, 4, 4, 0], #v[2, -2, 2, 2], #v[2, 6, 4, 7]],
      #v[#v[3, 2, 4, 3], #v[-4, -6, 0, -2], #v[7, 6, 5, 0], #v[7, -4, -3, 4], #v[-2, 2, 0, 4], #v[0, 0, 0, 0]],
      #v[#v[2, 1, 3, 3], #v[7, 7, 3, 1], #v[0, -3, 2, 1], #v[-3, 1, 2, 2], #v[6, 7, 5, 7], #v[7, 4, 5, 7]],
      #v[#v[5, 7, 0, 7], #v[2, -1, 5, 4], #v[-3, 1, 2, 2], #v[4, 5, 2, 4], #v[7, 7, 3, 5], #v[0, 0, 0, 0]],
      #v[#v[6, 7, 7, 7], #v[3, 3, 3, -1], #v[2, 4, 1, 2], #v[-2, 2, 2, 3], #v[-6, -2, -5, -6], #v[3, 3, 3, 4]],
      #v[#v[7, 7, 7, 2], #v[6, -2, 3, 2], #v[-3, 1, 2, 1], #v[-3, -3, -6, -3], #v[7, 7, 7, 7], #v[0, 0, 0, 0]],
      #v[#v[7, -4, 4, 4], #v[4, 0, 2, -1], #v[-4, -5, -4, -2], #v[0, 4, 1, 2], #v[3, 3, 5, 5], #v[5, 6, 7, 4]],
      #v[#v[0, -6, -6, 0], #v[6, 3, 4, 6], #v[-2, 2, 5, -4], #v[5, 7, 7, 7], #v[2, 6, 6, 7], #v[0, 0, 0, 0]],
      #v[#v[7, 3, 7, 1], #v[-2, 2, 5, -4], #v[3, 3, 5, 5], #v[2, 1, -3, -6], #v[3, 7, 7, 5], #v[0, -2, -6, -4]],
      #v[#v[-4, 1, 4, -5], #v[6, 2, 4, 6], #v[2, 1, -3, -6], #v[5, 7, 6, 2], #v[1, -1, -5, -2], #v[0, 0, 0, 0]]]
  exact {
  hp := by decide
  hq := by decide
  perm a h := (channels181.get ((ZMod.finEquiv 12).symm a)).get h
  shift a h j := ((shifts181.get ((ZMod.finEquiv 12).symm a)).get h).get j }

/-- Ordered retained X-check groups in the 181-station instance of Table S1. -/
def xGroups181 : Fin 3 → Fin 12 := (#v[8, 4, 0] : Vector (Fin 12) 3).get

/-- Ordered retained Z-check groups in the 181-station instance of Table S1. -/
def zGroups181 : Fin 3 → Fin 12 := (#v[10, 6, 2] : Vector (Fin 12) 3).get

/-- Candidate pairing of columns used to certify the static and ordered cancellations. -/
def pair181 (x z : Fin 3) (b : Fin 12) : Fin 12 :=
  (((#v[
    #v[#v[7, 2, 1, 5, 10, 3, 11, 0, 9, 8, 4, 6], #v[3, 10, 11, 0, 8, 9, 7, 6, 4, 5, 1, 2], #v[9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 11, 10]],
    #v[#v[3, 10, 11, 0, 8, 9, 7, 6, 4, 5, 1, 2], #v[9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 11, 10], #v[4, 5, 3, 2, 0, 1, 9, 10, 11, 6, 7, 8]],
    #v[#v[9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 11, 10], #v[4, 5, 3, 2, 0, 1, 9, 10, 11, 6, 7, 8], #v[1, 0, 9, 10, 6, 11, 4, 8, 7, 2, 3, 5]]] : Vector (Vector (Vector (Fin 12) 12) 3) 3).get x).get z).get b

set_option maxHeartbeats 1600000 in
/-- Kernel-checked pairing involution, channel and station equations, and visit order
for the actual tables, across all retained group pairs. -/
theorem route181_paired : ShiftPair route181 xGroups181 zGroups181 pair181 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change ∀ x z b, pair181 x z (pair181 x z b) = b
    decide
  · decide
  · have he : ∀ (x z : Fin 3) (b : Fin 12) (j : Fin 4),
        ((armChannel route181 (xGroups181 x) (pair181 x z b) * (armChannel route181 (xGroups181 x) b)⁻¹) j) =
        ((armChannel route181 (zGroups181 z) (pair181 x z b) * (armChannel route181 (zGroups181 z) b)⁻¹) j) := by
      decide +kernel
    intro x z b
    exact Equiv.ext (he x z b)
  · intro x z
    fin_cases x <;> fin_cases z <;> decide +kernel
  · decide

end Qatlib.Papers.Armillary26.Instances
