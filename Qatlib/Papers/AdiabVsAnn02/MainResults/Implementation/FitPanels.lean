/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitSweep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite interval certificates for the three reported penalty values

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Coherent Tunneling
variable {n m i j k q : ℕ} {a b c d s t x y z u v r p h l g ε δ : ℝ}

namespace TripleFit

/-- Lower thresholds for the two lowest energies at one mesh point. -/
structure Node where
  /-- Time numerator. -/
  x : ℕ
  /-- The lowest level is above this threshold. -/
  lo : ℤ
  /-- The second level is above this threshold. -/
  hi : ℤ
  /-- Location of the unique negative pivot in the second test. -/
  neg : ℕ
  deriving DecidableEq

/-- Lower certificate at a single time. -/
def below (q n b x : ℕ) (e : ℤ) : Test q n := ⟨x,b,e,fun _ => false⟩

/-- Test with one proposed negative pivot. -/
def single (q n b x : ℕ) (e : ℤ) (i : ℕ) : Test q n := ⟨x,b,e,fun j => j == i⟩

/-- Test with two proposed negative pivots. -/
def double (q n b x : ℕ) (e : ℤ) (i j : ℕ) : Test q n := ⟨x,b,e,fun k => k == i || k == j⟩

/-- Exact endpoint tests. -/
def Node.valid (q n b : ℕ) (v : Node) :=
  decide (v.neg ≤ n) && (below q n b v.x v.lo).check && (single q n b v.x v.hi v.neg).check

/-- Data at a right endpoint and at the midpoint of the interval. -/
structure Panel where
  /-- Right endpoint with lower thresholds. -/
  last : Node
  /-- Upper bound on the lowest level at the midpoint. -/
  top : ℤ
  /-- Negative pivot witnessing the upper bound. -/
  neg : ℕ

/-- The midpoint and both interpolation margins are checked as integers,
along with the complete ordered energy tests. -/
def Panel.valid (q n b : ℕ) (g : ℤ) (v : Node) (p : Panel) :=
  decide (v.x < p.last.x) && decide (2*((v.x+p.last.x)/2) = v.x+p.last.x) &&
    decide (p.neg ≤ n) && decide (g+4*p.top < v.lo+v.hi+2*p.last.lo) &&
    decide (g+4*p.top < p.last.lo+p.last.hi+2*v.lo) && p.last.valid q n b &&
    (single q n b ((v.x+p.last.x)/2) p.top p.neg).check

/-- Every adjacent pair shares exactly the same endpoint. -/
def stretch (q n b : ℕ) (g : ℤ) (stop : Node) : Node → List Panel → Bool
  | v, [] => decide (v = stop)
  | v, p::ps => p.valid q n b g v && stretch q n b g stop p.last ps

/-- Concatenate checked pieces without re-evaluating their determinants. -/
theorem splice {b : ℕ} {g : ℤ} {u v w : Node} {xs ys : List Panel}
    (hx : stretch q n b g v u xs = true) (hy : stretch q n b g w v ys = true) :
    stretch q n b g w u (xs++ys) = true := by
  induction xs generalizing u with
  | nil =>
    have he : u = v := of_decide_eq_true hx
    rw [he,List.nil_append]
    exact hy
  | cons p ps ih =>
    rw [stretch,Bool.and_eq_true] at hx
    rw [List.cons_append,stretch,hx.1,ih hx.2,Bool.true_and]

/-- An upper bound on the true minimum comes from a separate rational time. -/
structure Trial where
  /-- Time numerator. -/
  x : ℕ
  /-- Lower ground threshold. -/
  lo : ℤ
  /-- Upper second-level threshold. -/
  hi : ℤ
  /-- First negative pivot of the upper test. -/
  i : ℕ
  /-- Second negative pivot of the upper test. -/
  j : ℕ

/-- The trial gap is strictly below u/(2b). -/
def Trial.valid (q n b : ℕ) (u : ℤ) (p : Trial) :=
  decide (p.x ≤ b) && decide (p.i ≤ n) && decide (p.j ≤ n) && decide (p.i ≠ p.j) &&
    decide (p.hi-p.lo < u) && (below q n b p.x p.lo).check &&
    (double q n b p.x p.hi p.i p.j).check

end TripleFit

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
