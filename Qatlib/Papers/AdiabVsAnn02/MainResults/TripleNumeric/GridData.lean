/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric.Sweep

@[expose] public section

/-!
# Rational mesh and directed spectral checks for the n = 100 cubic spectrum at q = 3
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric

variable {n : ℕ}

namespace NumericTriple

/-- Common denominator for all interpolation times. Energy thresholds
use twice this denominator. -/
def base : ℕ := 687194767360000

/-- Integer upper threshold on the scaled minimum. -/
def cap : ℤ := 22346336394

/-- Integer lower bound sought on the entire continuous interval. -/
def floorValue : ℤ := 22333829939

/-- The sign pattern with no negative pivots. -/
def zeroTest (x : ℕ) (e : ℤ) : Cert 100 := ⟨x,base,e,fun _ => false⟩

/-- The sign pattern with a single negative pivot. -/
def oneTest (x : ℕ) (e : ℤ) (i : ℕ) : Cert 100 := ⟨x,base,e,fun k => k == i⟩

/-- The sign pattern with two designated negative pivots. -/
def twoTest (x : ℕ) (e : ℤ) (i j : ℕ) : Cert 100 :=
  ⟨x,base,e,fun k => k == i || k == j⟩

/-- Lower bounds on the two lowest levels at one rational time. -/
structure Node where
  /-- Numerator of the time. -/
  x : ℕ
  /-- Strictly positive pivots at this lower ground threshold. -/
  first : ℤ
  /-- Single negative pivot at this lower second-level threshold. -/
  second : ℤ
  /-- Position of the negative pivot. -/
  index : ℕ
  deriving DecidableEq

/-- Both spectral tests at the node have the required signs. -/
def Node.check (z : Node) : Bool :=
  decide (z.index < 101) && ((zeroTest z.x z.first).run 101).valid &&
    ((oneTest z.x z.second z.index).run 101).valid

/-- A right node and an upper ground test at its midpoint with the
previous node. -/
structure Panel where
  /-- Right endpoint. -/
  right : Node
  /-- Upper ground threshold at the midpoint. -/
  high : ℤ
  /-- Position of the negative pivot there. -/
  index : ℕ

/-- The panel's endpoints are ordered and its midpoint lies on the same
rational mesh. The integer margins will be justified by concavity. -/
def Panel.check (floor : ℤ) (p : Panel) (l : Node) : Bool :=
  decide (l.x < p.right.x) &&
    decide (2*((l.x+p.right.x)/2) = l.x+p.right.x) &&
    decide (p.index < 101) &&
    decide (floor+4*p.high < l.first+l.second+2*p.right.first) &&
    decide (floor+4*p.high < p.right.first+p.right.second+2*l.first) &&
    p.right.check && ((oneTest ((l.x+p.right.x)/2) p.high p.index).run 101).valid

/-- A chain of adjacent panels ending at a prescribed right time. -/
def chain (g : ℤ) (stop : Node) : Node → List Panel → Bool
  | z, [] => decide (z = stop)
  | z, p::ps => p.check g z && chain g stop p.right ps

/-- Two certified chains with the same intermediate node can be concatenated. -/
theorem append {g : ℤ} {x y z : Node} {u v : List Panel} (hu : chain g y x u = true)
    (hv : chain g z y v = true) : chain g z x (u++v) = true := by
  induction u generalizing x with
  | nil =>
    have he : x = y := of_decide_eq_true hu
    simpa only [he,List.nil_append] using hv
  | cons p l ih =>
    rw [chain,Bool.and_eq_true] at hu
    rw [List.cons_append,chain,hu.1,ih hu.2,Bool.true_and]

end NumericTriple

end Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric
