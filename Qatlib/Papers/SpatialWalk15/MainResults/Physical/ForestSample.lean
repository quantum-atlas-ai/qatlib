/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.BranchErrors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A single event for all marked vertices and all search parameters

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
open ProbabilityTheory
variable {P Q : ∀ m : ℕ, Sample m → Prop}


/-- The tolerance and degree are related by dη²=m⁴. -/
theorem tolerance_scale (hm : 0 < m) : widthAt m^2*degree m = (m:ℝ)^4 := by
  rw [widthAt,small_pow,degree]
  field_simp

/-- Positivity at nonzero graph orders. -/
theorem tolerance_pos (hm : 0 < m) : 0 < widthAt m :=
  pow_pos (small_pos hm) _

/-- Graph hypotheses shared by the dynamical and combinatorial parts. -/
structure Ready (m : ℕ) (G : Sample m) (a : ℝ) : Prop where
  /-- The adjacency matrix is close to the uniform projector. -/
  free : NearProjector (scaledGraph G (degree m)) (initial (Site m)) (2*widthAt m)
  /-- Per-vertex and averaged neighbor controls. -/
  localData : Accurate G (degree m) (widthAt m)
  /-- Degrees cannot be concentrated in any interval of diameter m⁵. -/
  dispersed : Dispersed G a (window m)
  /-- All but a small fraction of the roots support the full depth. -/
  exceptions : tally (fun i => ¬ LocalTree G i (reach m)) < a*nodes m

/-- All four estimates hold with high probability. Neither a starting
vector nor a jumping rate appears in the choice of event. -/
theorem ready (ha : 0 < a) : Frequent (fun m G => Ready m G a) := by
  apply ((tested.both (degree_spread ha)).both (few_chords ha)).implies
  filter_upwards [eventually_gt_atTop 0,width_limit.eventually_le_const
    (by norm_num : (0:ℝ)<1/2),width_bound,
    (depth_limit.comp nodes_limit).eventually (eventually_ge_atTop 2)] with m hm ht hw hk
  rintro G ⟨⟨hg,hd⟩,hc⟩
  have hn : Fintype.card (Site m) = nodes m := Fintype.card_fin _
  have hr := uniform_small hm
  have he : 1 ≤ widthAt m^2*degree m := by
    rw [tolerance_scale hm]
    exact one_le_pow₀ (by exact_mod_cast hm)
  have hs : Accurate G (degree m) (widthAt m) :=
    from_tests hg (by rw [hn,density_scale hm]) (degree_pos hm) (by rwa [hn])
      (tolerance_pos hm) ht he (by rwa [hn]) (by rwa [hn])
  refine ⟨?_,hs,hd,?_⟩
  · have h₁ := nodes_pos hm
    have h₂ : 2 ≤ depth (nodes m) := hk
    have hu := hg.1.projector (by rwa [hn]) (by rw [hn]; omega)
      (by rw [hn,density_scale hm]; exact degree_pos hm)
    rw [free,hn,density_scale hm] at hu
    apply hu.weaken
    have hv := radius_le h₁ (prob m)
    unfold sizeError at hv
    linarith
  refine lt_of_le_of_lt (tally_mono ?_) hc
  intro i hi
  exact ⟨hs.capped,not_not.mp hi⟩

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
