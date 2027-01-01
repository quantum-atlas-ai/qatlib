/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Schedule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Telescoping errors along the exact physical trajectory
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
open Schrodinger
open UniformSpace (Completion)
variable {M : ℕ}

/-- The physical pulse product applies the right-hand list first. -/
theorem product_append (xs ys : List (Gate (Hilbert M))) (v : Hilbert M) :
    product (xs++ys) v = product xs (product ys v) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,product,LinearIsometryEquiv.trans_apply,ih]

/-- A prefix of repeated physical blocks at a fixed local time. -/
def copies (gs : List (Flow (Wave M))) (k n : ℕ) (d : ℝ) :=
  ((repeatBlock (DomainFlow.block gs k) n).map fun g => extend (g.act d)).map realize

/-- One additional subinterval appends one full local block to
the already executed prefix. -/
theorem copies_succ (gs : List (Flow (Wave M))) (k n : ℕ) (d : ℝ) :
    copies gs k (n+1) d = steps gs k 1 d ++ copies gs k n d := by
  rw [copies,repeat_succ,List.map_append,List.map_append,steps,execution,repeat_succ]
  simp only [repeatBlock,List.replicate_zero,List.flatten_nil,List.append_nil,Nat.cast_one,div_one]
  rfl

/-- If the error of one block is at most η on the exact states
at each boundary, the error of the original repeated word is at
most rη. No projection is inserted into the computation. -/
theorem accumulate {gs : List (Flow (Wave M))} {k r : ℕ} {t η : ℝ} (hr : 0 < r)
    {X : Operator (Wave M)} {U : ℝ → Gate (Hilbert M)} (hu : Solves X U)
    (z : Hilbert M) (h : ∀ j : ℕ, j < r →
      ‖U (t/r) (U (j*(t/r)) z) - product (steps gs k 1 (t/r)) (U (j*(t/r)) z)‖ ≤ η) :
    ‖U t z - product (steps gs k r t) z‖ ≤ r*η := by
  let d := t/r
  let F := product (steps gs k 1 d)
  have main (n : ℕ) (hn : n ≤ r) :
      dist (U (n*d) z) (product (copies gs k n d) z) ≤ n*η := by
    induction n with
    | zero =>
      rw [Nat.cast_zero,zero_mul,zero_mul,hu.1]
      exact le_of_eq (dist_self _)
    | succ n ih =>
      have he : dist (U d (U (n*d) z)) (F (U (n*d) z)) ≤ η := by
        rw [dist_eq_norm]
        exact h n hn
      rw [Nat.cast_succ,add_mul,one_mul,add_comm _ d,hu.2.1,copies_succ,product_append,
        add_mul,one_mul,add_comm _ η]
      refine (dist_triangle _ (F (U (n*d) z)) _).trans (add_le_add he ?_)
      change dist (F _) (F _) ≤ _
      rw [LinearIsometryEquiv.dist_map]
      exact ih (Nat.le_of_succ_le hn)
  have hc := main r le_rfl
  rw [show (r:ℝ)*d = t by unfold d;field_simp,dist_eq_norm] at hc
  exact hc

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
