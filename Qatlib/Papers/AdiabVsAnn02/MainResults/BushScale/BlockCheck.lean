/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Int.Basic

@[expose] public section

/-!
# Exact two-by-two pivot signs for the bush of implications

The recurrence keeps a common denominator, three symmetric entries,
and the next denominator. It uses no division or floating-point arithmetic.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

variable {n : ℕ}

/-- A spectral threshold after multiplying the Hamiltonian by 2b. -/
structure BlockTest (n : ℕ) where
  /-- Numerator of the interpolation parameter. -/
  a : ℕ
  /-- Denominator of the interpolation parameter. -/
  b : ℕ
  /-- Integer spectral threshold in the scaled coordinates. -/
  e : ℤ
  /-- Claimed signs in layer order, with the true root first. -/
  negative : ℕ → Bool

/-- Fraction-free data before eliminating a two-component layer. -/
structure Front where
  /-- Denominator of the current three entries. -/
  q : ℤ
  /-- Numerator of the true-root diagonal. -/
  x : ℤ
  /-- Numerator of the cross entry. -/
  y : ℤ
  /-- Numerator of the false-root diagonal. -/
  z : ℤ
  /-- Next denominator, equal to the numerator determinant divided by q. -/
  d : ℤ
  /-- All earlier signs passed. -/
  ok : Bool

namespace BlockTest

variable (C : BlockTest n)

/-- Common diagonal shift at the physical threshold. -/
def base := ((C.b:ℤ)-C.a)*(2*(n:ℤ)+1)-C.e

/-- Diagonal entry on the true-root branch. -/
def first (i : ℕ) := C.base+2*(C.a:ℤ)*(n-(i:ℤ))

/-- Diagonal entry on the false-root branch. -/
def second := C.base+2*(C.a:ℤ)

/-- Root off-diagonal entry. -/
def cross := -((C.b:ℤ)-C.a)*(n+1:ℤ)

/-- Squared ordinary coupling from weight i to i+1. -/
def link (i : ℕ) := ((C.b:ℤ)-C.a)^2*(i+1:ℤ)*(n-(i:ℤ))

/-- Strict sign test for a scalar diagonal pivot. -/
def sign (x y : ℤ) (neg : Bool) :=
  if neg then decide (x*y < 0) else decide (0 < x*y)

/-- Sign test for both pivots of a single root pair. -/
def pass (i : ℕ) (w : Front) :=
  sign w.x w.q (C.negative (2*i)) && sign w.d w.x (C.negative (2*i+1))

/-- Integer update for the next pair, recording the test on the current pair. -/
def advance (i : ℕ) (w : Front) : Front :=
  let u := C.first (i+1)
  let t := C.second
  let c := C.cross
  let r := C.link i
  ⟨w.d,w.d*u-r*w.z,w.d*c+r*w.y,w.d*t-r*w.x,
    w.d*(u*t-c*c)-r*(u*w.x+2*c*w.y+t*w.z)+r*r*w.q,w.ok && C.pass i w⟩

/-- Data on entry to weight i. -/
def run : ℕ → Front
  | 0 => ⟨1,C.first 0,C.cross,C.second,C.first 0*C.second-C.cross*C.cross,true⟩
  | i+1 => C.advance i (run i)

/-- Strict verification of all 2(n+1) scalar pivot signs. -/
def Accepted := (C.run (n+1)).ok = true

instance : Decidable C.Accepted := inferInstanceAs (Decidable ((C.run (n+1)).ok = true))

end BlockTest

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
