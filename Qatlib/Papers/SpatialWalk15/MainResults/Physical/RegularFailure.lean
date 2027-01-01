/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.RegularMarks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The fixed reciprocal-degree procedure on uniformly random regular graphs

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Regular
open Forest Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j u v w x y z : V}
variable {G A : SimpleGraph V} {k r n m R L : ℕ}
variable {a b c d ε δ η σ E B K C M T q : ℝ}
variable {H : Matrix V V ℂ} {ψ χ Z : EuclideanSpace ℂ V} {S F : Finset V}
variable {Y : V → EuclideanSpace ℂ V} {e p t : ℝ}


/-- Mean success at the specified rate from a single prepared state
and with a single measurement clock. Both may be chosen from the graph. -/
def ByReciprocal (G : SimpleGraph V) (k : ℕ) (C ε : ℝ) :=
  ∃ (ψ : EuclideanSpace ℂ V) (T : ℝ), ‖ψ‖ = 1 ∧ 0 ≤ T ∧
    T ≤ C*Real.sqrt (Fintype.card V) ∧
    ε ≤ (∑ i, fromInput G i (1/k) T ψ)/(Fintype.card V:ℝ)

/-- On the uniform regular sample it suffices to prove the comparison
on the graphs which actually have positive mass. -/
theorem draw_mono {P Q : SimpleGraph V → Prop}
    (h : ∀ G, UniformDegree G k → P G → Q G) :
    (draw V k).real {G | P G} ≤ (draw V k).real {G | Q G} := by
  rw [draw_count,draw_count]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro G hg
  obtain ⟨hf,hp⟩ := Finset.mem_filter.mp hg
  exact Finset.mem_filter.mpr ⟨hf,h G (in_family.mp hf) hp⟩

/-- For fixed degree, success implies a positive density of nontree
roots at a fixed radius. -/
theorem need_defects (hk : 2 ≤ k) (hc : 0 < C) (he : 0 < ε) :
    ∃ R, ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      UniformDegree G k → ByReciprocal G k C ε →
      ε/4*(n:ℝ) ≤ tally (fun i => ¬ LocalTree G i R) := by
  obtain ⟨R,hR⟩ := good_marks hk hc (Real.sqrt_pos_of_pos (half_pos he))
    (show 0 < ε/4 by positivity)
  refine ⟨R,?_⟩
  filter_upwards [hR,eventually_gt_atTop 0] with n hn hp
  rintro G hg ⟨ψ,T,hψ,ht,hu,ha⟩
  rw [Fintype.card_fin] at hu ha
  by_contra! hd
  have hj := all_marks G (fun i => Real.sqrt (ε/2) ≤ Forest.amplitude G (1/k) T ψ i)
    R hd (hn G ψ T hg hψ ht hu)
  have hs := count_to_total G (1/k) T (Real.sqrt (ε/2)) hψ
  rw [Real.sq_sqrt (half_pos he).le,Fintype.card_fin] at hs
  rw [le_div_iff₀ (by positivity)] at ha
  linarith

/-- Vanishing probability of success at reciprocal degree, even with
arbitrary common inputs and clocks. For inadmissible orders the measure
is zero. The next result gives the probability-one formulation. -/
theorem reciprocal_failure (hk : 2 ≤ k) (hc : 0 < C) (he : 0 < ε) :
    Tendsto (fun n => (draw (Fin n) k).real {G | ByReciprocal G k C ε}) atTop (𝓝 0) := by
  obtain ⟨R,hR⟩ := need_defects hk hc he
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (local_law (k := k) (by omega) (show 0 < ε/4 by positivity) R)
  filter_upwards [hR] with n hn
  exact draw_mono hn

/-- Along any unbounded sequence of admissible orders, a uniformly
drawn k-regular graph with high probability admits no such procedure.
In particular this includes every fixed k at least three. -/
theorem uniform_failure (hk : 2 ≤ k) (hc : 0 < C) (he : 0 < ε) {f : ℕ → ℕ}
    (hf : Tendsto f atTop atTop) (hl : ∀ᶠ m in atTop, Legal k (f m)) :
    Tendsto (fun m => (draw (Fin (f m)) k).real {G | ¬ ByReciprocal G k C ε})
      atTop (𝓝 1) := by
  have ht := ((reciprocal_failure hk hc he).comp hf).const_sub 1
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hl] with m hm
  let _ : IsProbabilityMeasure (draw (Fin (f m)) k) := normalized hm
  exact (probReal_compl_eq_one_sub (μ := draw (Fin (f m)) k)
    (graph_measurable {G | ByReciprocal G k C ε})).symm

end Regular

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
