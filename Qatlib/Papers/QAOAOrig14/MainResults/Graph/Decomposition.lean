/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Label

@[expose] public section

/-!
# The finite weighted decomposition of Eq. (25)

Evaluate a single f_g on a representative of each marked isomorphism
type. All dependence on the original graph is then in the counts of
the labels. Counting those labels still requires reading the graph.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

variable {V : Type} [DecidableEq V] {p : ℕ} {u v : V}

namespace Graph

variable {G : SimpleGraph V} [G.LocallyFinite]


open scoped Classical

variable [Fintype V] [Fintype G.edgeSet] {D : ℕ} (hd : ∀ x, G.degree x ≤ D+1)

/-- The types occurring in an instance. -/
def occurring (p : ℕ) : Finset (Kind (2 * widthSum D p)) :=
  Finset.univ.image (label hd p)

/-- The number of input edges of a given marked type. -/
def occurrences (p : ℕ) (g : Kind (2 * widthSum D p)) : ℕ :=
  (Finset.univ.filter fun e : ↥G.edgeFinset => label hd p e = g).card

/-- Every edge contributes to exactly one table entry. -/
theorem count_edges (p : ℕ) :
    ∑ g ∈ occurring hd p, occurrences hd p g = G.edgeFinset.card := by
  simpa only [Finset.card_univ,Fintype.card_coe] using!
    (Finset.card_eq_sum_card_image (s := Finset.univ) (f := label hd p)).symm

/-- Equation (25) for the actual unscaled mean and every pair of angle
vectors. The weighted summands act on at most 2·widthSum(D,p) qubits. -/
theorem equation25 (β γ : Fin p → ℝ) :
    (instanceOf G).mean β γ =
      ∑ g ∈ occurring hd p, (occurrences hd p g : ℝ) * evalKind β γ g := by
  let f := fun e : ↥G.edgeFinset => edgeScore G β γ e.val
  have h : (instanceOf G).mean β γ = ∑ e, f e := by
    rw [mean_sum,← Finset.sum_attach G.edgeFinset]
    rfl
  rw [h,← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) (t := occurring hd p) (g := label hd p)
      (fun e he => Finset.mem_image.mpr ⟨e,he,rfl⟩) f]
  refine Finset.sum_congr rfl fun g _ => ?_
  unfold occurrences
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_congr rfl fun e he => ?_
  exact (label_score hd β γ e).trans (congrArg (evalKind β γ) (Finset.mem_filter.mp he).2)

/-- The number of table entries to evaluate after classification is
bounded independently of the input graph. -/
theorem table_bound (p : ℕ) :
    (occurring hd p).card ≤ Nat.card (Kind (2 * widthSum D p)) := by
  let _ := Fintype.ofFinite (Kind (2 * widthSum D p))
  rw [Nat.card_eq_fintype_card]
  exact Finset.card_le_univ _

end Graph

end Qatlib.Papers.QAOAOrig14.MainResults
