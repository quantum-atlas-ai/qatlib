/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Execution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Error accumulation with a total discarded-norm budget
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
open UniformSpace (Completion)
open Coupled.Schrodinger
variable {q k m r : ℕ} {s t ε δ : ℝ} {U : ℝ → Gate (Hilbert 1)} {z : Hilbert 1}


/-- A total Hilbert-norm budget at the r true starting points.
The low approximant can change at every point. No projection
is applied to a state of the approximating circuit. -/
def TailBudget (U : ℝ → Gate (Hilbert 1)) (z : Hilbert 1)
    (m r : ℕ) (t δ : ℝ) :=
  ∃ e : ℕ → ℝ, (∑ j ∈ Finset.range r, e j) ≤ δ ∧
    ∀ j : ℕ, j < r → NearLow m (e j) (U (j*(t/r)) z)

/-- A uniform trajectory bound is sufficient to control the
total budget. The linear dependence on r is explicit. -/
theorem uniform_tail (h : LowOrbit U z m t δ) (ht : 0 ≤ t) (hr : 0 < r) :
    TailBudget U z m r t (r*δ) := by
  refine ⟨fun _ => δ,by simp,fun j hj => h _ ⟨by positivity,?_⟩⟩
  calc
    _ ≤ (r:ℝ)*(t/r) := by gcongr
    _ = _ := by field_simp

/-- It suffices to budget one quarter of ε over all the
segment starts. A constant ε/(4r) is one possible split. -/
theorem quarter_tail (h : LowOrbit U z m t (ε/(4*r))) (ht : 0 ≤ t) (hr : 0 < r) :
    TailBudget U z m r t (ε/4) := by
  rw [show ε/4 = (r:ℝ)*(ε/(4*r)) by field_simp]
  exact uniform_tail h ht hr

/-- Sum the different one-step errors using unitarity.
The word on the left is the actual list repeated r times. -/
theorem accumulate_errors (hu : Solves (generators q).sum U) (hr : 0 < r)
    (e : ℕ → ℝ)
    (h : ∀ j : ℕ, j < r →
      ‖U (t/r) (U (j*(t/r)) z) - product (word q k 1 (t/r)) (U (j*(t/r)) z)‖ ≤ e j) :
    ‖U t z - product (word q k r t) z‖ ≤ ∑ j ∈ Finset.range r, e j := by
  let d := t/r
  let F := product (word q k 1 d)
  have main (n : ℕ) (hn : n ≤ r) :
      dist (U (n*d) z) (product (copies (pulses q) k n d) z) ≤ ∑ j ∈ Finset.range n, e j := by
    induction n with
    | zero =>
      rw [Nat.cast_zero,zero_mul,hu.1,Finset.sum_range_zero]
      exact le_of_eq (dist_self _)
    | succ n ih =>
      have he : dist (U d (U (n*d) z)) (F (U (n*d) z)) ≤ e n := by
        rw [dist_eq_norm]
        exact h n hn
      rw [Nat.cast_succ,add_mul,one_mul,add_comm _ d,hu.2.1,copies_succ,
        product_append,Finset.sum_range_succ,add_comm _ (e n)]
      refine (dist_triangle _ (F (U (n*d) z)) _).trans (add_le_add he ?_)
      change dist (F _) (F _) ≤ _
      rw [LinearIsometryEquiv.dist_map]
      exact ih (Nat.le_of_succ_le hn)
  have hh := main r le_rfl
  rw [show (r:ℝ)*d = t by unfold d;field_simp,dist_eq_norm] at hh
  exact hh

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
