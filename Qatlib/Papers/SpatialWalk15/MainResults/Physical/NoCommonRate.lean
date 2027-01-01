/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.SparseLetters
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.RemoteTransfer
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.PairedLimit
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A constant normalized gap does not guarantee a common search procedure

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
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

namespace Decoration

variable {δ₀ D : ℝ} {i j : V}
variable {q l : ℕ} {γ : ℝ}
open Function

/-- At one fixed rate and with one initial state, a mark exists
whose probability is below the target at every time. Neither the rate
nor the waiting time needs a bound. -/
theorem obstruction (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ (γ : ℝ) (ψ : EuclideanSpace ℂ (Base q × Label)), ‖ψ‖ = 1 →
      ∃ i : Base q × Label, ∀ t : ℝ, fromInput (graph q) i γ t ψ < ε := by
  let δ := Real.sqrt (ε/4)
  have hd : 0 < δ := by unfold δ; positivity
  have hs : δ^2 = ε/4 := Real.sq_sqrt (by positivity)
  have hr := rho_limit.comp size_limit
  filter_upwards [eventually_ge_atTop 90,hr.eventually_le_const (half_pos hd),
    hr.eventually_le_const (show (0:ℝ) < 1/2 by norm_num),
    response_limit.eventually (gt_mem_nhds hd),
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 45).eventually_le_const
      (show 0 < ε/16 by positivity)] with q hq ha hb hc hf
  intro γ ψ hψ
  obtain ⟨a,ht,hu⟩ := light_letter hq hψ
  have hg := (gap (by omega : 40 ≤ q)).2
  obtain ⟨b,hb'⟩ := incompatible (G := base q) hg (valency_large (by omega)) hd
    (by rw [card]; exact ha) (by rw [card]; exact hb) (by rw [card]; exact hc)
    (repeated a) γ
  refine ⟨(repeated a,b),?_⟩
  intro t
  refine (compare_at hψ a ht b γ t).trans_lt ?_
  have hj : hit (graph q) (repeated a,b) γ t < δ^2 := hb' t
  linarith

/-- The hypothesis of Lemma 1 remains fully usable with the
multiplier chosen separately for each mark. -/
theorem tuned :
    ∀ᶠ q : ℕ in atTop, ∀ i : Base q × Label, ∃ γ t : ℝ, 0 < γ ∧
      Real.pi/2 ≤ ρ (size q)*t ∧ ρ (size q)*t ≤ 18*Real.pi ∧
      1/70 ≤ hit (graph q) i γ t := by
  have ht := rho_limit.comp size_limit
  have hu : Tendsto (fun q => readCost (17/18)*ρ (size q)) atTop (𝓝 0) := by
    simpa using ht.const_mul (readCost (17/18))
  filter_upwards [eventually_ge_atTop 40,ht.eventually_le_const (show (0:ℝ) < 1/2 by norm_num),
    hu.eventually_le_const (show (0:ℝ) < 1/70 by norm_num)] with q hq hr hc
  intro i
  have hg := (gap hq).2
  have hd : 0 < (valency q:ℝ) := lt_trans (by norm_num) (valency_large (by omega))
  have hp := rho_pos (size_pos (show 0 < q by omega))
  have he : ‖⟪initial (Base q × Label),ket i⟫_ℂ‖ = ρ (size q) := by
    rw [initial_overlap,card,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  obtain ⟨a,t,ha,_,hl,hb,hh⟩ := hg.search (ket_norm i) he hp hr
  have hy : 0 < a := by linarith
  refine ⟨a/valency q,t,by positivity,hl,hb.trans_eq (by ring),?_⟩
  rw [hit_eq]
  exact le_trans (by rw [floorProb]; linarith) (hh (-1) (by norm_num))

/-- The regular-graph quantifier separation at identical labelled graph
orders. One common input with a common rate cannot serve all targets,
although the two-sided spectral hypothesis holds and every target
individually admits square-root time search. -/
theorem constant_gap_failure (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop,
      ConnectedBand (graph q) (valency q) (17/18) ∧
      Gap (scaledGraph (graph q) (valency q)) (initial (Base q × Label)) (17/18) ∧
      (∀ i, ∃ γ t : ℝ, 0 < γ ∧ Real.pi/2 ≤ ρ (size q)*t ∧ ρ (size q)*t ≤ 18*Real.pi ∧
        1/70 ≤ hit (graph q) i γ t) ∧
      ∀ (γ : ℝ) (ψ : EuclideanSpace ℂ (Base q × Label)), ‖ψ‖ = 1 →
        ∃ i, ∀ t : ℝ, fromInput (graph q) i γ t ψ < ε := by
  filter_upwards [eventually_ge_atTop 40,tuned,obstruction he] with q hq ht hu
  exact ⟨(gap hq).1,(gap hq).2,ht,hu⟩

end Decoration

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
