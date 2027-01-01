/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Nat.Basic

@[expose] public section

/-!
# Unsigned dyadic arithmetic for interval checks

The difference of the first two naturals represents a signed center.
The last natural is an absolute error radius. All three components use
the same denominator. No machine floating-point operation enters the
numerical checks.
-/

set_option autoImplicit false


namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

/-- Two nonnegative terms of a signed center and an absolute radius. -/
structure Ball where
  /-- Positive term. -/
  p : ℕ
  /-- Negative term. -/
  n : ℕ
  /-- Error in units of the fixed denominator. -/
  r : ℕ
  deriving DecidableEq

namespace Ball

/-- Fixed denominator shared by the real coordinates. -/
def unit : ℕ := 2^128

/-- Enclose a nonnegative rational using one outward unit. -/
def ratio (a b : ℕ) : Ball := ⟨unit*a/b,0,1⟩

instance : Zero Ball := ⟨⟨0,0,0⟩⟩
instance : One Ball := ⟨⟨unit,0,0⟩⟩
instance : Add Ball := ⟨fun x y => ⟨x.p+y.p,x.n+y.n,x.r+y.r⟩⟩
instance : Sub Ball := ⟨fun x y => ⟨x.p+y.n,x.n+y.p,x.r+y.r⟩⟩
instance : Neg Ball := ⟨fun x => ⟨x.n,x.p,x.r⟩⟩

/-- Remove the common part of the two terms without changing the center. -/
def trim (x : Ball) : Ball := ⟨x.p-x.n,x.n-x.p,x.r⟩

/-- Scale all components by a nonnegative integer. -/
def times (x : Ball) (m : ℕ) : Ball := ⟨m*x.p,m*x.n,m*x.r⟩

/-- Divide both parts of the center separately, allowing for the
difference of two remainders and the remainder in the radius. -/
def divide (x : Ball) (m : ℕ) : Ball := ⟨x.p/m,x.n/m,x.r/m+2⟩

/-- Add one outward unit for a transcendental tail. -/
def widen (x : Ball) : Ball := ⟨x.p,x.n,x.r+1⟩

/-- Form a product before restoring the common denominator. -/
def product (x y : Ball) : Ball :=
  ⟨x.p*y.p+x.n*y.n,x.n*y.p+x.p*y.n,(x.p+x.n)*y.r+(y.p+y.n+y.r)*x.r⟩

instance : Mul Ball := ⟨fun x y => (x.product y).divide unit⟩

end Ball

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
