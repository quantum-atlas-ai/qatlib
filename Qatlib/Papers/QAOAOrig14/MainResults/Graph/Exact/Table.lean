/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Paths
public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Recover
public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Accounting.Census

@[expose] public section

/-!
# The physical objective as a fixed family of rational polynomials
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact

open Optimization MvPolynomial
variable {K : Type} [Fintype K] {p : ℕ}

/-- Weighted rational polynomial evaluation for an arbitrary fixed
catalogue of circuit functions. Only the coefficients w depend on
the graph. -/
def total (P : K → MvPolynomial (Coord p) ℚ) (w : K → ℝ)
    (x : Coord p → ℝ) : ℝ := ∑ k, w k * aeval x (P k)

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [G.LocallyFinite] [Fintype G.edgeSet] {D : ℕ} (hd : ∀ j, G.degree j ≤ D+1)

open scoped Classical

/-- Types outside the support of the input histogram have weight zero. -/
theorem zero_weight (k : Kind (2 * widthSum D p)) (hk : k ∉ occurring hd p) :
    occurrences hd p k = 0 := by
  rw [occurrences,Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  exact hk (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩)

/-- The exact mean of the original graph circuit, for all angle
pairs, equals the evaluation of a fixed polynomial catalogue
against the zero-extended histogram of marked edge types. -/
theorem total_eq (a : Angles p) [Fintype (Kind (2 * widthSum D p))] :
    total (catalogue p (2 * widthSum D p)) (fun k => occurrences hd p k)
      (encode a) = objective (instanceOf G) a := by
  rw [objective,equation25 hd]
  simp only [total,catalogue_correct]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro k _ hk
  rw [zero_weight hd k hk,Nat.cast_zero,zero_mul]

/-- Decoding any feasible point preserves the exact polynomial
objective on the actual graph instance. -/
theorem decode_value {x : Coord p → ℝ} (hx : Admissible x)
    [Fintype (Kind (2 * widthSum D p))] :
    total (catalogue p (2 * widthSum D p)) (fun k => occurrences hd p k) x =
      objective (instanceOf G) (decode x) := by
  simpa only [encode_decode hx] using total_eq hd (decode x)

end Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact
