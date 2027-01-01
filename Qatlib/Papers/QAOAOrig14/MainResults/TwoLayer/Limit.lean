/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Bipartite
public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Zero

@[expose] public section

/-!
# Depth-two limits for cubic graph sequences with sublinear short cycle counts

All estimates use the actual cut objective. The limiting cut ratio
depends on the classical optimum fraction, which is exactly one for
bipartite instances.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

namespace TwoLayer

open Filter Topology
open Qatlib.Papers.QAOADepthCut22.MainResults

open Graph Optimization

/-- The fraction of the edge set cut by the best classical string. -/
def classical {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :=
  best (instanceOf G) / G.edgeFinset.card

/-- The best expected edge fraction of the actual two-layer circuit. -/
def fraction {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :=
  maximum (instanceOf G) 2 / G.edgeFinset.card

/-- The finite deficit bound in per-edge units. -/
theorem fraction_error {V : Type} [DecidableEq V] [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [G.LocallyFinite] [Fintype G.edgeSet] (hd : G.IsRegularOfDegree 3) :
    |fraction G - optimum| ≤ (supports G).card / (Fintype.card V : ℝ) * 15 := by
  have hc : (0 : ℝ) < G.edgeFinset.card := by exact_mod_cast (edge_count hd).1
  have hl : (Fintype.card V : ℝ) ≤ G.edgeFinset.card := by exact_mod_cast (edge_count hd).2
  have hp : (0 : ℝ) < Fintype.card V := by positivity
  have h := div_le_div_of_nonneg_right (maximum_error hd) hc.le
  rw [← abs_of_pos hc,← abs_div] at h
  rw [sub_div,abs_of_pos hc,mul_div_cancel_left₀ _ hc.ne'] at h
  refine h.trans ?_
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hp hl)
    (by norm_num)

variable {V : ℕ → Type} [∀ n, DecidableEq (V n)] [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    (G : ∀ n, SimpleGraph (V n)) [∀ n, (G n).LocallyFinite] [∀ n, Fintype (G n).edgeSet]

/-- A sublinear census of the vertex supports of triangles, squares and pentagons. -/
def fewShort : Prop :=
  Tendsto (fun n => (supports (G n)).card / (Fintype.card (V n) : ℝ)) atTop (𝓝 0)

variable (hd : ∀ n, (G n).IsRegularOfDegree 3) (hs : fewShort G)

include hd hs

/-- The optimized cut fraction converges to the exact finite tree optimum. -/
theorem fraction_limit : Tendsto (fun n => fraction (G n)) atTop (𝓝 optimum) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  unfold fewShort at hs
  have h := hs.mul_const (15 : ℝ)
  rw [zero_mul] at h
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => fraction_error (hd n)) h

/-- The limiting approximation ratio on bipartite graphs is the
maximum of the 14-qubit response. -/
theorem bipartite_limit (hb : ∀ n, (G n).IsBipartite) :
    Tendsto (fun n => cutRatio (G n)) atTop (𝓝 optimum) := by
  simp only [cutRatio,bipartite_cut (hb _)]
  exact fraction_limit G hd hs

/-- The denominator may differ from the edge count on nonbipartite graphs.
This exact limit separates the local mean from that global effect. -/
theorem ratio_limit {r : ℝ} (hr : 0 < r)
    (hc : Tendsto (fun n => classical (G n)) atTop (𝓝 r)) :
    Tendsto (fun n => cutRatio (G n)) atTop (𝓝 (optimum / r)) := by
  refine ((fraction_limit G hd hs).div hc hr.ne').congr' (Eventually.of_forall ?_)
  intro n
  have he : (0 : ℝ) < (G n).edgeFinset.card := by exact_mod_cast (edge_count (hd n)).1
  exact div_div_div_cancel_right₀ he.ne' _ _

/-- A positive limiting fraction of unavoidable uncut edges gives a
strictly better limiting ratio. -/
theorem strict_improvement {r : ℝ} (hr : 0 < r) (hl : r < 1)
    (hc : Tendsto (fun n => classical (G n)) atTop (𝓝 r)) :
    ∃ L : ℝ, optimum < L ∧ Tendsto (fun n => cutRatio (G n)) atTop (𝓝 L) :=
  ⟨_,(lt_div_iff₀ hr).mpr (mul_lt_of_lt_one_right optimum_pos hl),
    ratio_limit G hd hs hr hc⟩

end TwoLayer

end Qatlib.Papers.QAOAOrig14.MainResults
