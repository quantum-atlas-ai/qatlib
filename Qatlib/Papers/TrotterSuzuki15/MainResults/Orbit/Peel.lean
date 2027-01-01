/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Triangle
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Single
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Applying a physical pulse to a finite jet

We study the fixed-state version of the product estimate (5) in [TrotterSuzuki15].
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory DomainFlow
open UniformSpace Filter Set
open scoped Topology InnerProductSpace

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {J : Type} [Fintype J] {H : J → Operator D} {U : ℝ → Gate (Completion D)}
variable {A B X Y : Operator D} {v w : D} {z : ℝ → D} {t x y a b C M h : ℝ}
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- Action on real scalar multiples in the completion. -/
theorem linear_scale (G : Gate (Completion D)) (t : ℝ) (w : Completion D) :
    G (t • w) = t • G w :=
  map_smul (G.toLinearEquiv.toLinearMap.restrictScalars ℝ) t w

/-- A pulse acting on a polynomial requires only the remainders on
its finitely many coefficient vectors, all in the original domain. -/
theorem remove_first (p : Pulse D) (xs : List (Operator D)) (n : ℕ) (v : D)
    (ht : 0 ≤ t) {K : ℕ → ℝ}
    (hk : ∀ j ∈ Finset.range n, ‖(p.gen^(n-j)) (jets xs j v)‖ ≤ K j) :
    ‖p.act t (polynomial (jets xs) n t v) -
      polynomial (jets (p.gen::xs)) n t v‖ ≤ (∑ j ∈ Finset.range n, K j) * t^n := by
  rw [split, polynomial, map_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  rw [linear_scale, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hh := pulse_bound p.law (jets xs j v) (n-j) ht (hk j hj)
  refine (mul_le_mul_of_nonneg_left hh (pow_nonneg ht j)).trans_eq ?_
  rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (Finset.mem_range.mp hj).le]

/-- The physical action of an ordered pulse list. -/
def applyList (ps : List (Pulse D)) (t : ℝ) : Gate (Completion D) :=
  product (ps.map fun p => p.act t)

/-- The leftmost pulse acts last. -/
theorem apply_cons (p : Pulse D) (ps : List (Pulse D)) (t : ℝ) (w : Completion D) :
    applyList (p::ps) t w = p.act t (applyList ps t w) := by
  simp only [applyList,List.map_cons,product,LinearIsometryEquiv.trans_apply]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit
