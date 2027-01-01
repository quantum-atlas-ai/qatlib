/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric.Levels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Division-free certificates for the lowest two levels at any triple penalty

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

/-- Rational time, integer threshold and the proposed pivot signs for
one sample of the symmetric chain. -/
structure Test (q n : ℕ) where
  /-- Time numerator. -/
  a : ℕ
  /-- Time denominator. -/
  b : ℕ
  /-- Energy threshold in units 1/(2b). -/
  e : ℤ
  /-- Proposed locations of the negative pivots. -/
  negative : ℕ → Bool

/-- Store only absolute minor sizes, checking the sign before subtraction. -/
structure Sweep where
  /-- Absolute size one step back. -/
  previous : ℕ
  /-- Current absolute size. -/
  value : ℕ
  /-- All prefix tests passed, with no zero pivots. -/
  ok : Bool

namespace Test

variable (T : Test q n)

/-- Reuse the physical units and bonds of the n-bit rational tests. -/
def units : TripleNumeric.Cert n := ⟨T.a,T.b,T.e,T.negative⟩

/-- Twice the field normalization times three. -/
def strength := 6*(T.b-T.a)*((n-1)*(n-1-1)/2)

/-- Diagonal for the shifted Hamiltonian scaled by 12b. The polynomial
part is exactly six times the original cost, for arbitrary q. -/
def diag (i : ℕ) : ℤ :=
  let w := (i:ℤ)
  let z := (n:ℤ)-w
  let cost := 3*(q:ℤ)*w*z*(z-1)+3*w*(w-1)*z+w*(w-1)*(w-2)
  (T.strength:ℤ)*n-6*T.e+2*(T.a:ℤ)*cost

/-- Squared coefficient at the edge just before i. -/
def link (i : ℕ) := T.strength^2*i*(n+1-i)

/-- One fraction-free Schur-complement step. The sign of the preceding
pivot determines which side receives the edge contribution. -/
def update (i : ℕ) (s : Sweep) : Sweep :=
  let c := T.diag i
  let p := T.link i*s.previous
  let x := c.toNat*s.value+(if T.negative (i-1) then p else 0)
  let y := (-c).toNat*s.value+(if T.negative (i-1) then 0 else p)
  let v := if T.negative i then y-x else x-y
  ⟨s.value,v,s.ok && decide (0 < v)⟩

/-- Exactly the first i weights. -/
def steps : ℕ → Sweep
  | 0 => ⟨0,1,true⟩
  | i+1 => T.update i (steps i)

/-- Check the time and all n+1 signs with exact integer operations. -/
def check := decide (T.a ≤ T.b) && (T.steps (n+1)).ok

/-- Signed orientation of a pivot. -/
def direction (i : ℕ) : ℝ := if T.negative i then -1 else 1

/-- The signed real pivot, using the ratio of successive absolute minors. -/
def pivot (i : Fin (n+1)) :=
  T.direction i*(T.steps (i.val+1)).value/(T.steps i).value

/-- Every prefix of an accepted test was checked. -/
theorem prefix_ok (h : T.check = true) (hi : i ≤ n+1) : (T.steps i).ok = true := by
  induction hi using Nat.decreasingInduction with
  | self => exact (Bool.and_eq_true _ _ |>.mp h).2
  | of_succ i _ ih =>
    rw [steps,update] at ih
    exact (Bool.and_eq_true _ _ |>.mp ih).1

/-- The checked magnitude is always strictly positive. -/
theorem value_pos (h : T.check = true) (hi : i ≤ n+1) : 0 < (T.steps i).value := by
  cases i with
  | zero => exact Nat.zero_lt_one
  | succ i =>
    have he := T.prefix_ok h hi
    rw [steps,update] at he ⊢
    exact of_decide_eq_true ((Bool.and_eq_true _ _ |>.mp he).2)

end Test

end TripleFit

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
