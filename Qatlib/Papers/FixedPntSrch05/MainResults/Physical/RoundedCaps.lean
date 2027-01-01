/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.LogDemand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Least admissible budgets for the non-strict tolerance in v3

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Real Qatlib.Papers.QuantumSearch05.MainResults
variable {q m n : ℕ} {ε d x : ℝ}

namespace Budget

/-- Least odd-exponent query budget. -/
def anyDepth (x : ℝ) := ⌈(x-1)/2⌉₊

/-- Number of classical tests, allowing a last untested draw. -/
def classical (x : ℝ) := ⌈x-1⌉₊

/-- Depth in the phase recursion. -/
def depth (x : ℝ) := ⌈logb 3 x⌉₊

/-- Actual data calls, not recursive depth. -/
def phase (x : ℝ) := queries (depth x)

/-- Characterization for any positive or zero number of probes. -/
theorem least (x : ℝ) (q : ℕ) :
    anyDepth x ≤ q ↔ x ≤ ((2*q+1:ℕ):ℝ) := by
  rw [anyDepth,Nat.ceil_le]
  push_cast
  constructor <;> intro h <;> linarith

/-- Characterization for the classical program. -/
theorem least_classical (x : ℝ) (q : ℕ) :
    classical x ≤ q ↔ x ≤ ((q+1:ℕ):ℝ) := by
  rw [classical,Nat.ceil_le,Nat.cast_add,Nat.cast_one,sub_le_iff_le_add]

/-- The nested ceiling printed for the new algorithm has exactly the same
value as a single ceiling here. -/
theorem nested (x : ℝ) : anyDepth x = ⌈(⌈x-1⌉₊:ℝ)/2⌉₊ := by
  have he : ∀ q : ℕ, ⌈(⌈x-1⌉₊:ℝ)/2⌉₊ ≤ q ↔ anyDepth x ≤ q := by
    intro q
    rw [Nat.ceil_le,div_le_iff₀ (by norm_num),← Nat.cast_ofNat (n:=2) (R:=ℝ),
      ← Nat.cast_mul,Nat.cast_le,Nat.ceil_le,least]
    push_cast
    constructor <;> intro h <;> linarith
  exact le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)

/-- Necessity and sufficiency on the powers of three. -/
theorem least_depth (hx : 0 < x) (m : ℕ) :
    depth x ≤ m ↔ x ≤ ((3^m:ℕ):ℝ) := by
  rw [depth,Nat.ceil_le,logb_le_iff_le_rpow (by norm_num) hx,Real.rpow_natCast]
  norm_cast

/-- An exact least-cap test for each of the three procedures. -/
theorem accepted (he : 0 < ε) (hu : ε < 1) (hd : 0 < d) (hd' : d < ε)
    (q m : ℕ) :
    let x := demand ε d
    (ε^(2*q+1) ≤ d ↔ anyDepth x ≤ q) ∧ (ε^(q+1) ≤ d ↔ classical x ≤ q) ∧
    (ε^(3^m) ≤ d ↔ depth x ≤ m) := by
  have hp := zero_lt_one.trans (large hd hd' hu)
  simp only [weak he hu hd,least,least_classical,least_depth hp,and_self]

/-- The recursive cap achieves the tolerance with the actual number of calls. -/
theorem sufficient (he : 0 < ε) (hu : ε < 1) (hd : 0 < d) (hd' : d < ε) :
    ε^(2*phase (demand ε d)+1) ≤ d := by
  rw [phase,← three_pow_eq_two_mul_queries]
  exact (accepted he hu hd hd' 0 _).2.2.mpr le_rfl

end Budget

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
