/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Optimum

@[expose] public section

/-!
# A uniform finite-size error bound on arbitrary cubic graphs

At most one unit of readout error can arise at each exceptional edge.
The estimate holds uniformly in the angles, so optimization on the
finite graph and on model (36) incurs the same additive error bound.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

namespace TwoLayer

open Filter Topology
open Qatlib.Papers.QAOADepthCut22.MainResults

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

open Graph Optimization Finset

variable [Fintype V] [G.LocallyFinite] [Fintype G.edgeSet]
  (hd : G.IsRegularOfDegree 3)

include hd in
/-- The full circuit mean differs from the repeated tree response by
at most fifteen per distinct short cycle support. -/
theorem mean_error (β γ : Fin 2 → ℝ) :
    |(instanceOf G).mean β γ - G.edgeFinset.card * response β γ| ≤
      (supports G).card * (15 : ℝ) := by
  let f := fun e => edgeScore G β γ e - response β γ
  have hit (e : Sym2 V) (he : e ∈ G.edgeFinset) :
      |f e| ≤ if e ∈ exceptions G then 1 else (0 : ℝ) := by
    dsimp only [f]
    split
    · obtain ⟨x₀,x₁⟩ := edge_range (G := G) β γ e
      have h : response β γ ∈ Set.Icc (0 : ℝ) 1 := value_range _ _ _ _
      exact abs_sub_le_iff.mpr
        ⟨by linarith [h.1],by linarith [h.2]⟩
    · next he' => rw [edge_response β γ hd he he',sub_self,abs_zero]
  have hl := (Finset.abs_sum_le_sum_abs f G.edgeFinset).trans (Finset.sum_le_sum hit)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hl
  have hc := card_le_card (show G.edgeFinset.filter (fun e => e ∈ exceptions G) ⊆
      exceptions G from fun _ h => (mem_filter.mp h).2)
  rw [mean_sum,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  exact hl.trans (by exact_mod_cast hc.trans (exceptions_card G hd))

include hd in
/-- Finite graph depth-two maximum compared to the common tree optimum.
The graph's angles and the tree's angles may be different. -/
theorem maximum_error :
    |maximum (instanceOf G) 2 - G.edgeFinset.card * optimum| ≤
      (supports G).card * (15 : ℝ) := by
  obtain ⟨a,ha,he⟩ := (maximum_attained (instanceOf G) 2).1
  obtain ⟨b,hb,hb'⟩ := optimum_attained.1
  change response b.1 b.2 = optimum at hb'
  change (instanceOf G).mean a.1 a.2 = _ at he
  have h₁ := (abs_le.mp (mean_error hd a.1 a.2)).2
  have h₂ := (abs_le.mp (mean_error hd b.1 b.2)).1
  have h₃ := mul_le_mul_of_nonneg_left (le_optimum ha)
    (Nat.cast_nonneg (α := ℝ) G.edgeFinset.card)
  have h₄ : (instanceOf G).mean b.1 b.2 ≤ maximum (instanceOf G) 2 :=
    le_maximum _ hb
  rw [hb'] at h₂
  rw [he] at h₁
  exact abs_le.mpr ⟨by linarith only [h₂,h₄],by linarith only [h₁,h₃]⟩

end TwoLayer

end Qatlib.Papers.QAOAOrig14.MainResults
