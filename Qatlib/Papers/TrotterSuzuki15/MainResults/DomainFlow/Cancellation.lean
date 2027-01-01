/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Block
public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Jet
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact cancellation of the lower orders for unbounded generators
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- The degree-below-q part of the left generator of a product.
Each summand contains the corresponding initial product as its prefix. -/
def partialGenerator (xs : List (Operator D)) (q : ℕ) (u : ℝ) : Operator D :=
  ∑ j ∈ Finset.range xs.length, truncation (xs.take j) (xs.getD j 0) q u

/-- A zero generator has a zero matrix in every chart. -/
theorem Chart.matrix_zero (C : Chart D) : C.matrix 0 = 0 := by
  simp [Chart.matrix]

/-- Finite coordinates preserve the sum of the short prefix
polynomials at every finite degree. -/
theorem copies_partial (xs : List (Operator D)) (q : ℕ) (u : ℝ) :
    Copies (partialGenerator xs q u) (fun C =>
      let w := xs.map C.matrix
      ∑ j ∈ Finset.range w.length,pfConjTrunc (w.take j) (w.getD j 0) q u) := by
  have h (C : Chart D) (j : ℕ) :
      (xs.map C.matrix).getD j 0 = C.matrix (xs.getD j 0) := by
    simpa only [C.matrix_zero] using (List.getD_map (l := xs) (d := 0) (n := j) C.matrix)
  simp only [List.length_map,← List.map_take,h]
  exact copies_sum (Finset.range xs.length) fun j _ => copies_truncation (xs.take j) (xs.getD j 0) q u

/-- The actual derivative defect has no terms below degree 2(k+1).
The proof transfers a finite polynomial identity pointwise. It
requires no truncation limit for the unbounded generators. -/
theorem cancellation (hs : List (Flow D)) (k : ℕ) (u : ℝ) :
    partialGenerator ((block hs k).map Flow.gen) (2*(k+1)) u =
      (hs.map Flow.gen).sum := by
  refine (copies_partial _ _ _).unique (copies_list _) fun C => ?_
  rw [block_matrix]
  let ws := (hs.map Flow.gen).map C.matrix
  let xs := recursiveSuzukiGenerators ws k
  have h := sub_eq_zero.mp (pf_defect_prefix_polynomial_zero xs ws.sum (2*(k+1))
    (by omega) (recursive_suzuki_all_even_order_coefficients _ ws k) u)
  rw [← h]
  exact (Fin.sum_univ_eq_sum_range
    (fun j => pfConjTrunc (xs.take j) (xs.getD j 0) (2*(k+1)) u) xs.length).symm

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
