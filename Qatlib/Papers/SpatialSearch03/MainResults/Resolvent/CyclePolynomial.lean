/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.CycleSymbol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Polynomial form of the zero-mode subtraction on a cycle

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}


/-- The linear and quadratic coefficients in the finite geometric identity. -/
def linearRamp (n : ℕ) (z : ℂ) :=
  ∑ k ∈ range n, ((k:ℂ)+1) * z^k

def quadraticRamp (n : ℕ) (z : ℂ) :=
  ∑ k ∈ range n, ((k:ℂ)+1) * ((n:ℂ)-k-1) * z^k

theorem linearRamp_succ (n : ℕ) (z : ℂ) :
    linearRamp (n+1) z = linearRamp n z + ((n:ℂ)+1)*z^n := by
  rw [linearRamp,linearRamp,sum_range_succ]

theorem quadraticRamp_succ (n : ℕ) (z : ℂ) :
    quadraticRamp (n+1) z = quadraticRamp n z + linearRamp n z := by
  rw [quadraticRamp,quadraticRamp,linearRamp,sum_range_succ,← sum_add_distrib]
  push_cast
  rw [show (n:ℂ) + 1 - n - 1 = 0 by ring,mul_zero,zero_mul,add_zero]
  exact sum_congr rfl fun _ _ => by ring

theorem linearRamp_one (n : ℕ) : linearRamp n 1 = (n:ℂ) * (n+1) / 2 := by
  induction n with
  | zero => simp [linearRamp]
  | succ n ih => rw [linearRamp_succ,ih,one_pow];push_cast;ring

theorem quadraticRamp_one (n : ℕ) :
    quadraticRamp n 1 = (n:ℂ) * ((n:ℂ)^2-1) / 6 := by
  induction n with
  | zero => simp [quadraticRamp]
  | succ n ih => rw [quadraticRamp_succ,ih,linearRamp_one];push_cast;ring

theorem linearRamp_identity (n : ℕ) (z : ℂ) :
    (1-z)^2 * linearRamp n z = 1 - ((n:ℂ)+1)*z^n + n*z^(n+1) := by
  induction n with
  | zero => simp [linearRamp]
  | succ n ih =>
    rw [linearRamp_succ,mul_add,ih]
    push_cast
    rw [pow_succ z (n+1),pow_succ z n]
    ring

theorem quadraticRamp_identity (n : ℕ) (z : ℂ) :
    (1-z)^2 * quadraticRamp n z =
      (n:ℂ) * (1 + z^n) - (1+z) * ∑ k ∈ range n, z^k := by
  induction n with
  | zero => simp [quadraticRamp]
  | succ n ih =>
    rw [quadraticRamp_succ,mul_add,ih,linearRamp_identity,sum_range_succ]
    push_cast
    rw [pow_succ]
    ring

/-- At any nontrivial nth root the geometric sum disappears. -/
theorem quadraticRamp_root {z : ℂ} (hz : z ≠ 1) (hn : z^n = 1) :
    (1-z)^2 * quadraticRamp n z = 2*n := by
  have he := geom_sum_mul z n
  rw [hn,sub_self] at he
  have h := (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hz)
  rw [quadraticRamp_identity,h,hn]
  ring

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
