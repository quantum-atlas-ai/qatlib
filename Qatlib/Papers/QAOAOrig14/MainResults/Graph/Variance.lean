/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Covariance
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Variance of a single QAOA cut on a bounded-degree graph

Equations (28)–(30). Work at arbitrary depth and retain the full
dependence of the variance coefficient on the degree and depth.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

variable {V : Type} [DecidableEq V] {p : ℕ} {u v : V}

namespace Graph

variable {G : SimpleGraph V} [G.LocallyFinite]


open Qatlib.Papers.QAOACSP16.TypicalQaoa
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable [Fintype V] [Fintype G.edgeSet] (β γ : Fin p → ℝ)

variable {D : ℕ} (hd : ∀ x, G.degree x ≤ D+1)

include hd in
/-- Each row of the covariance matrix contributes at most the
geometric coefficient in Eq. (29). -/
theorem covariance_row {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    (∑ f ∈ G.edgeFinset, scoreCovariance (distribution β γ G) (score e) (score f)) ≤
      2 * (widthSum D (2*p+1) : ℝ) := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    have h : G.Adj a b := by simpa using he
    let J := treeEdges G (2*p+1) a b
    have hs : J ⊆ G.edgeFinset := fun _ hj => SimpleGraph.mem_edgeFinset.mpr (tree_edge h hj)
    rw [← Finset.sum_subset hs (fun _ hf hn => covariance_zero β γ h hf hn)]
    refine (Finset.sum_le_sum (fun f _ =>
      scoreCovariance_le_one (distribution β γ G) (score s(a,b)) (score f)
        (score_range _) (score_range _))).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,mul_one]
    have hj : J.card ≤ 2 * widthSum D (2*p+1) :=
      (Nat.le_succ _).trans (edges_bound hd h (2*p+1))
    exact_mod_cast hj

omit [G.LocallyFinite] in
/-- The variance of the measured integer cut is the ordered double
sum of its edge covariances. -/
theorem equation28 :
    (distribution β γ G).variance (cut G.edgeFinset) =
      ∑ e ∈ G.edgeFinset, ∑ f ∈ G.edgeFinset,
        scoreCovariance (distribution β γ G) (score e) (score f) := by
  let a : ↥G.edgeFinset → (V → Bool) → ℝ := fun e => score e.val
  have h : cut G.edgeFinset = fun x => ∑ e, a e x := by
    funext x
    rw [cut,← Finset.sum_attach G.edgeFinset]
    rfl
  rw [h,variance_sum_eq_sum_covariance,← Finset.sum_attach G.edgeFinset]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_attach G.edgeFinset]
  rfl

include hd in
/-- Equation (30) with the measured Born law, at arbitrary p and
maximum degree at most D+1. -/
theorem equation30 :
    (distribution β γ G).variance (cut G.edgeFinset) ≤
      2 * widthSum D (2*p+1) * G.edgeFinset.card := by
  rw [equation28]
  refine (Finset.sum_le_sum (fun _ he => covariance_row β γ hd he)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

/-- In the degree-two case the coefficient is exactly 4p+4. -/
theorem degree_two (h : ∀ x, G.degree x ≤ 2) :
    (distribution β γ G).variance (cut G.edgeFinset) ≤
      (4*(p:ℝ)+4) * G.edgeFinset.card := by
  refine (equation30 β γ (D := 1) h).trans_eq ?_
  rw [linear_width]
  push_cast
  ring

end Graph

end Qatlib.Papers.QAOAOrig14.MainResults
