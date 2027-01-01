/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Concentration

@[expose] public section

/-!
# Concentration along varying graphs and depths

Use the full geometric factor for growing depth. A sufficient hypothesis
is that this factor is sublinear in the number of edges, uniformly over
the chosen angle lists.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

namespace Graph

open Filter Topology
open Qatlib.Papers.QAOADepthCut22.MainResults


open Qatlib.Concepts.MonteCarloMean.FinDistBounds
variable {D p : ℕ}

/-- One measurement differs from its actual mean by more than δ times
the edge count. -/
def atypical {V : Type} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (β γ : Fin p → ℝ) (δ : ℝ) :=
  (distribution β γ G).probEvent (fun ω : Fin 1 → V → Bool =>
    δ * G.edgeFinset.card < |cut G.edgeFinset (ω 0) - (instanceOf G).mean β γ|)

/-- Relative deviations cost the geometric factor divided by the number of edges. -/
theorem relative_tail {V : Type} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] [Fintype G.edgeSet]
    (hd : ∀ x, G.degree x ≤ D+1) (hm : 0 < G.edgeFinset.card)
    (β γ : Fin p → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ atypical G β γ δ ∧ atypical G β γ δ ≤
      (2 / δ^2) * ((widthSum D (2*p+1) : ℝ) / G.edgeFinset.card) := by
  refine ⟨Finset.sum_nonneg (fun _ _ =>
    Finset.prod_nonneg fun _ _ => (distribution β γ G).nonneg _),?_⟩
  have ht := single_tail β γ hd (mul_pos hδ (show (0 : ℝ) < G.edgeFinset.card by positivity))
  exact ht.trans_eq (by field_simp)

/-- A coarse bound valid also for the zero and unit branching factors. -/
theorem width_power (D p : ℕ) : widthSum D p ≤ (D+1)^p := by
  induction p with
  | zero => simp [widthSum]
  | succ p ih =>
    rw [width_step,pow_succ',add_mul,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.one_le_iff_ne_zero.mpr (by positivity))

variable {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (G : ∀ i, SimpleGraph (V i)) [∀ i, (G i).LocallyFinite] [∀ i, Fintype (G i).edgeSet]
  (hd : ∀ i x, (G i).degree x ≤ D+1)
  (hm : Tendsto (fun i => ((G i).edgeFinset.card : ℝ)) atTop atTop)

include hd hm

/-- For any sequence of angles, the upper and lower relative tails vanish
when the dependence-neighbourhood bound is sublinear in the edge count. -/
theorem concentration_limit (P : ℕ → ℕ) (β γ : ∀ i, Fin (P i) → ℝ)
    (hw : Tendsto (fun i => (widthSum D (2*P i+1) : ℝ) / (G i).edgeFinset.card)
      atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun i => atypical (G i) (β i) (γ i) δ) atTop (𝓝 0) := by
  have h := hw.const_mul (2 / δ^2)
  rw [mul_zero] at h
  have hh := (hm.eventually (eventually_gt_atTop 0)).mono (fun i hi =>
    relative_tail (hd i) (by exact_mod_cast hi) (β i) (γ i) hδ)
  exact squeeze_zero' (hh.mono fun _ hi => hi.1) (hh.mono fun _ hi => hi.2) h

/-- At fixed degree and depth, concentration needs no control of the
angle sequence or the graph order apart from growth of the edge count. -/
theorem fixed_concentration (β γ : ℕ → Fin p → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun i => atypical (G i) (β i) (γ i) δ) atTop (𝓝 0) :=
  concentration_limit G hd hm (fun _ => p) β γ (tendsto_const_nhds.div_atTop hm) hδ

end Graph

end Qatlib.Papers.QAOAOrig14.MainResults
