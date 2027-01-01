/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.OneStep.Guarantee
public import Qatlib.Papers.QAOAOrig14.MainResults.Cubic.Minimum
public import Qatlib.Papers.QAOAOrig14.MainResults.Optimization.Monotone
public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Bipartite

@[expose] public section

/-!
# From the physical one-step maximum to the density ratio

The cost angle comes first in the two-dimensional density domain and
second in the actual gate-pair data structure. Both maxima are attained.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

namespace OneStep

open Filter Topology
open Qatlib.Papers.QAOADepthCut22.MainResults

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {p : ℕ}

open Cubic Graph Optimization
open scoped Classical

variable [Nonempty V] [G.LocallyFinite] [Fintype G.edgeSet] (hd : G.IsRegularOfDegree 3)

/-- Exact change of angle convention at depth one. -/
theorem angle_pair (a : ℝ × ℝ) :
    a ∈ angleDomain ↔ (single a.2,single a.1) ∈ box 1 :=
  ⟨fun h => ⟨⟨fun _ => h.1.2,fun _ => h.1.1⟩,fun _ => h.2.2,fun _ => h.2.1⟩,
    fun h => ⟨⟨h.1.2 0,h.1.1 0⟩,h.2.2 0,h.2.1 0⟩⟩

include hd in
/-- At every angle pair the density formula computes the true
expected cut divided by the graph order. -/
theorem density_eq (a : ℝ × ℝ) :
    let n := (Fintype.card V : ℝ)
    (instanceOf G).mean (single a.2) (single a.1) =
      n * profile (S G/n) (T G/n) (K G/n) a := by
  rw [mean_sum]
  exact (normalize hd _ _ (cubic_edge hd a.1 a.2) (fun _ => false)).2.1

include hd in
/-- Equations (33) and (35) after optimizing over the original box,
with the correction for complete four-vertex components. -/
theorem equation33 :
    let n := (Fintype.card V : ℝ)
    maximum (instanceOf G) 1 =
      n * bestDensity (S G/n) (T G/n) (K G/n) := by
  let n := (Fintype.card V : ℝ)
  have hp : 0 < n := by unfold n;positivity
  have hb := best_attained (S G/n) (T G/n) (K G/n)
  refine le_antisymm ?_ ?_
  · obtain ⟨⟨b,t⟩,ht,hr⟩ := (maximum_attained (instanceOf G) 1).1
    have he (v : Fin 1 → ℝ) : single (v 0) = v := by
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    let a := (t 0,b 0)
    have ha : a ∈ angleDomain := by
      apply (angle_pair a).mpr
      dsimp only [a]
      rw [he b,he t]
      exact ht
    have hc := density_eq hd a
    dsimp only [a] at hc
    rw [he,he] at hc
    rw [← hr]
    exact hc.le.trans (mul_le_mul_of_nonneg_left (hb.2 ⟨a,ha,rfl⟩) hp.le)
  · obtain ⟨a,ha,he⟩ := hb.1
    have hu := le_maximum (instanceOf G) ((angle_pair a).mp ha)
    change (instanceOf G).mean (single a.2) (single a.1) ≤ _ at hu
    rw [density_eq hd a] at hu
    exact (congrArg (n * ·) he.symm).le.trans hu

include hd in
/-- Equation (34) in a form that also covers a cut of size zero.
The normalized optimal ratio multiplies every classical cut value. -/
theorem equation34 (w : V → Bool) :
    let n := (Fintype.card V : ℝ)
    bestRatio (S G/n) (T G/n) (K G/n) * cut G.edgeFinset w ≤ maximum (instanceOf G) 1 := by
  let n := (Fintype.card V : ℝ)
  have h := domain hd
  have hb := h.budget_ge
  have hp := guarantee_le_best h
  have hx := (normalize hd _ _ (cubic_edge hd 0 0) w).2.2
  have hn := guarantee_bounds.1
  have hpositive : 0 ≤ bestRatio (S G/n) (T G/n) (K G/n) :=
    le_trans (by norm_num : (0:ℝ) ≤ 0.69245) (hn.le.trans hp)
  refine le_trans (mul_le_mul_of_nonneg_left hx hpositive) ?_
  rw [equation33 hd,bestRatio]
  have hd' : budget (S G/n) (T G/n) (K G/n) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hb)
  dsimp only [n] at hd'
  rw [mul_left_comm,div_mul_cancel₀ _ hd']

end OneStep

end Qatlib.Papers.QAOAOrig14.MainResults
