/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ThreeLetters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact adjacency action on the three coordinate lines

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Hamming

variable {q r k : ℕ} {a b c d ε γ t : ℝ}


/-- Sum on the line varying the first letter. -/
def X (f : Word q → ℂ) (i : Word q) := ∑ r, f (r,i.2)

/-- Sum on the line varying the second letter. -/
def Y (f : Word q → ℂ) (i : Word q) := ∑ r, f (i.1,r,i.2.2)

/-- Sum on the line varying the third letter. -/
def Z (f : Word q → ℂ) (i : Word q) := ∑ r, f (i.1,i.2.1,r)

/-- Off the diagonal at most one line contributes. At the diagonal
all three lines contribute, and adjacency has no loop. -/
theorem line_entry (i j : Word q) (z : ℂ) :
    (graph q).adjMatrix ℂ i j*z + (if j = i then 3*z else 0) =
      (if j.2 = i.2 then z else 0) +
      (if j.1 = i.1 ∧ j.2.2 = i.2.2 then z else 0) +
      (if j.1 = i.1 ∧ j.2.1 = i.2.1 then z else 0) := by
  rw [adjMatrix_apply]
  by_cases h : j = i
  · subst j
    simp
    ring
  have hn : i ≠ j := Ne.symm h
  have hu : ¬ (j.1 = i.1 ∧ j.2.1 = i.2.1 ∧ j.2.2 = i.2.2) :=
    fun e => h (Prod.ext e.1 (Prod.ext e.2.1 e.2.2))
  have he : j.2 = i.2 ↔ j.2.1 = i.2.1 ∧ j.2.2 = i.2.2 := Prod.ext_iff
  by_cases h₁ : j.1 = i.1 <;> by_cases h₂ : j.2.1 = i.2.1 <;> by_cases h₃ : j.2.2 = i.2.2 <;>
    simp_all [graph]

/-- Matrix action is the sum over all three full lines less
the three diagonal copies. -/
theorem line_action (f : Word q → ℂ) (i : Word q) :
    ((graph q).adjMatrix ℂ *ᵥ f) i + 3*f i = X f i + Y f i + Z f i := by
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => line_entry i j (f j))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at hsum
  have hx : ∑ j : Word q, (if j.2 = i.2 then f j else 0) = X f i := by
    rw [Fintype.sum_prod_type]
    simp [X]
  have hy : ∑ j : Word q, (if j.1 = i.1 ∧ j.2.2 = i.2.2 then f j else 0) = Y f i := by
    simp [Fintype.sum_prod_type,ite_and,Y]
  have hz : ∑ j : Word q, (if j.1 = i.1 ∧ j.2.1 = i.2.1 then f j else 0) = Z f i := by
    simp [Fintype.sum_prod_type,ite_and,Z]
    rw [Finset.sum_comm]
    simp
  rw [hx,hy,hz] at hsum
  simpa only [mulVec,dotProduct,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using hsum

/-- Every vertex has the stated degree. -/
theorem regular (q : ℕ) : (graph q).IsRegularOfDegree (valency q) := by
  intro i
  have hp : 0 < q := lt_of_le_of_lt (Nat.zero_le _) i.1.isLt
  have hu := line_action (fun _ : Word q => 1) i
  rw [adjMatrix_mulVec_apply] at hu
  simp [X,Y,Z] at hu
  have ht : ((graph q).degree i : ℂ) = (valency q:ℂ) := by
    rw [valency,Nat.cast_mul,Nat.cast_sub hp]
    push_cast
    linear_combination hu
  exact_mod_cast ht

end Hamming

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
