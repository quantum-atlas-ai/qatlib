/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ForestThreshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Simultaneous events on the growing neighborhood sequence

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


/-- Vanishing failure under the actual binomial measure at the
specified orders. -/
def Frequent (P : ∀ m : ℕ, Sample m → Prop) :=
  Tendsto (fun m => chance (prob m) {G | ¬ P m G}) atTop (𝓝 0)

/-- Translate back to the probability of the stated event. -/
theorem Frequent.probability (h : Frequent P) :
    Tendsto (fun m => chance (prob m) {G | P m G}) atTop (𝓝 1) := by
  have hh : Tendsto (fun m => 1-chance (prob m) {G | ¬ P m G}) atTop (𝓝 1) := by
    unfold Frequent at h
    simpa using h.const_sub 1
  refine hh.congr fun m => ?_
  have he : chance (prob m) {G | ¬ P m G} = 1-chance (prob m) {G | P m G} :=
    probReal_compl_eq_one_sub (μ := binomialRandom (Site m) (prob m))
      (graph_measurable {G | P m G})
  rw [he,sub_sub_cancel]

/-- An eventual vanishing error envelope suffices. -/
theorem via_limit {f : ℕ → ℝ} (he : Tendsto f atTop (𝓝 0))
    (h : ∀ᶠ m in atTop, chance (prob m) {G | ¬ P m G} ≤ f m) : Frequent P :=
  squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) h he

/-- Transport along a deterministic implication at each large order. -/
theorem Frequent.implies (h : Frequent P) (he : ∀ᶠ m in atTop, ∀ G, P m G → Q m G) :
    Frequent Q := by
  unfold Frequent at h
  apply via_limit h
  filter_upwards [he] with m hm
  exact measureReal_mono fun G hG hp => hG (hm G hp)

/-- Combine on the same sample. -/
theorem Frequent.both (h : Frequent P) (g : Frequent Q) :
    Frequent (fun m G => P m G ∧ Q m G) := by
  unfold Frequent at h g
  have he := h.add g
  rw [add_zero] at he
  exact via_limit he (Eventually.of_forall fun _ => failed_and le_rfl le_rfl)

/-- Joint moment and drift estimates without conditioning on a vertex. -/
theorem tested : Frequent (fun m G => Tested (prob m) G) := by
  have hu : Tendsto (fun m => (depth (nodes m):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (depth_limit.comp nodes_limit)
  have hh := (tail_limit.comp nodes_limit).add (hu.const_div_atTop (1/32:ℝ))
  rw [add_zero] at hh
  apply via_limit hh
  filter_upwards [depth_room,eventually_gt_atTop 0,
    nodes_limit.eventually depth_eventually] with m hr hm hk
  have hv : 0 < Fintype.card (Site m) := by simpa [Site] using nodes_pos hm
  have ht : 0 < depth (Fintype.card (Site m)) := by simpa [Site] using hk
  have hd : 0 < scale (Fintype.card (Site m)) (prob m) := by
    rw [show Fintype.card (Site m) = nodes m from Fintype.card_fin _,density_scale hm]
    exact degree_pos hm
  have hb := atypical (Site m) (prob m) ht (by simpa [Site] using hr.2)
  have hf := drift_tail (Site m) (prob m) hv ht hd
  simpa only [Tested,Site,Fintype.card_fin,Function.comp_apply] using failed_and hb hf

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
