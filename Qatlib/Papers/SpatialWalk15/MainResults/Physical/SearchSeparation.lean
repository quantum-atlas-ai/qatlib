/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.AllOrders
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.AllMarks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Separating mark-wise tuning from a common search on the same graph

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory
open SimpleGraph hiding degree
open scoped Classical
namespace Forest
open Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j k v w u z : V}
variable {G A : SimpleGraph V} {r n m R L : ℕ} {p : unitInterval}
variable {a b c d ε δ η σ : ℝ}
open Sparse (degree degree_pos small small_pos small_pow small_limit window)
variable {S D : Finset V} {x y z₀ f g : V → ℝ} {q t B M K C L₀ : ℝ}
variable {E : ℝ}
variable {γ e T : ℝ} {ψ Z : EuclideanSpace ℂ V}


/-- A single physical procedure with positive average success over
the unknown mark. Its choices may use the sampled graph. -/
def CommonSearch (G : SimpleGraph V) (C ε : ℝ) :=
  ∃ (γ T : ℝ) (ψ : EuclideanSpace ℂ V), ‖ψ‖ = 1 ∧ 0 ≤ T ∧
    T ≤ C*Real.sqrt (Fintype.card V) ∧
    ε ≤ (∑ i, fromInput G i γ T ψ)/(Fintype.card V:ℝ)

/-- The probability that any such procedure exists tends to zero
along the admissible sparse sequence. -/
theorem uncommon (hc : 0 < C) (he : 0 < ε) :
    Tendsto (fun m => chance (prob m) {G : Sample m | CommonSearch G C ε}) atTop (𝓝 0) := by
  have ht : Frequent (fun _ G => ¬CommonSearch G C ε) := by
    apply (common_start hc he).implies
    filter_upwards with m
    rintro G hg ⟨γ,T,ψ,hψ,hT,hu,hε⟩
    rw [Fintype.card_fin] at hu hε
    exact (hg γ T ψ hψ hT hu).not_ge hε
  simpa only [Frequent,not_not] using ht

/-- Counterexample at an edge probability specified for every n.
The argument rules out even a fixed positive average success, hence
also a uniform lower bound at every vertex. -/
theorem common_search_failure (hc : 0 < C) (he : 0 < ε) :
    PaperRange allOrders ∧ (∀ n, 0 < (allOrders n:ℝ) ∧ (allOrders n:ℝ) < 1) ∧
      ¬ Whp allOrders (fun _ G => CommonSearch G C ε) := by
  refine ⟨orders_range,interior_density,fun h => ?_⟩
  exact zero_ne_one (tendsto_nhds_unique (uncommon hc he) (restrict_orders h).probability)

/-- Both assertions hold on the same random graphs. A mark-dependent
rate gives near-perfect success for every mark at the fixed clock.
No common choice reaches a prescribed constant average probability. -/
theorem quantifiers (hc : 0 < C) (he : 0 < ε) :
    ∃ u v : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0) ∧
      Tendsto (fun m => chance (prob m) {G : Sample m |
        (∀ i, ∃ γ : ℝ, 0 < γ ∧ |degree m*γ-1| ≤ u m ∧
          1-v m ≤ hit G i γ (Real.pi/2*Real.sqrt (nodes m))) ∧
        ¬ CommonSearch G C ε}) atTop (𝓝 1) := by
  obtain ⟨u,v,hu,hv,ht⟩ := tuned_search orders_range
  refine ⟨u ∘ nodes,v ∘ nodes,hu.comp nodes_limit,hv.comp nodes_limit,?_⟩
  apply Frequent.probability
  apply ((restrict_orders ht).both (common_start hc he)).implies
  filter_upwards [orders_match,eventually_gt_atTop 0] with m hm hp
  rintro G ⟨hg,hf⟩
  constructor
  · intro i
    obtain ⟨γ,hγ,hb,hh⟩ := hg i
    rw [hm,← scale,density_scale hp] at hb
    exact ⟨γ,hγ,hb,hh⟩
  rintro ⟨γ,T,ψ,hψ,hT,hw,hε⟩
  rw [Fintype.card_fin] at hw hε
  exact (hf γ T ψ hψ hT hw).not_ge hε

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
