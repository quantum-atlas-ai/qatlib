/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Exact
public import Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Repetitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite-sample guarantees on the original ring

Independent measurements at the common maximizing angles give
the additive-one target on page 8. Allowing a proportional slack
also gives a repetition count independent of the ring size.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring

open Optimization Sampling
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

variable {p r : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] [Fintype G.edgeSet] (hd : G.IsRegularOfDegree 2) (hc : G.Connected)
    (hn : 2*p+2 ≤ Fintype.card V) {a : Angles p}
    (he : pathValue a.1 a.2 = (2*(p:ℝ)+1)/(2*p+2)) {s : ℝ} (hs : 0 < s)
include hd hc hn he hs

/-- Additive-one target of Section IV with explicit confidence. -/
theorem page_eight (hr : Real.log s * (Fintype.card V + 1) ≤ r) :
    1 - 1/s ≤ (law (Graph.instanceOf G) a.1 a.2).probEvent
      (fun ω : Fin r → V → Bool => ∃ i,
        Fintype.card V * (2*(p:ℝ)+1)/(2*p+2) - 1 ≤ cut G.edgeFinset (ω i)) := by
  have h := success (Graph.instanceOf G) a.1 a.2 (by norm_num : (0:ℝ) < 1) hs (r := r)
    (by rw [Fintype.card_coe,edge_number hd,div_one]; exact hr)
  rw [mean_path hd hc hn,he,← mul_div_assoc,Graph.instance_cost] at h
  exact h

/-- At confidence 1−1/s, a number of shots depending only on p
and s achieves a fraction p/(p+1) of the entire edge count. -/
theorem size_free (hr : Real.log s * (2*(p:ℝ)+3) ≤ r) :
    1 - 1/s ≤ (law (Graph.instanceOf G) a.1 a.2).probEvent
      (fun ω : Fin r → V → Bool => ∃ i,
        Fintype.card V * (1 - 1/((p:ℝ)+1)) ≤ cut G.edgeFinset (ω i)) := by
  have hv : 0 < Fintype.card V := by omega
  let δ := (Fintype.card V : ℝ) / (2*p+2:ℝ)
  have hd' : 0 < δ := by unfold δ; positivity
  have h := success (Graph.instanceOf G) a.1 a.2 hd' hs (r := r) (by
    rw [Fintype.card_coe,edge_number hd]
    refine le_trans (le_of_eq ?_) hr
    unfold δ
    field_simp
    ring)
  have hmean : (Graph.instanceOf G).mean a.1 a.2 - δ =
      Fintype.card V * (1 - 1/((p:ℝ)+1)) := by
    rw [mean_path hd hc hn,he]
    unfold δ
    field_simp
    ring
  rw [hmean,Graph.instance_cost] at h
  exact h

end Qatlib.Papers.QAOAOrig14.MainResults.Ring
