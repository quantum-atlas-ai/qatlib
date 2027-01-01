/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.DisjointEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two distinct readings of the normalized Laplacian in note 11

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

namespace Components

open Regular

/-- Two independent eigenstates at the specified level. -/
def Repeated (H : Matrix V V ℂ) (a : ℝ) :=
  ∃ x y : EuclideanSpace ℂ V, x ≠ 0 ∧ y ≠ 0 ∧ ⟪x,y⟫_ℂ = 0 ∧
    op H x = (a:ℂ) • x ∧ op H y = (a:ℂ) • y

/-- A perfect matching has the bottom and top normalized Laplacian
levels 0 and 2, both repeated. Thus second smallest is 0 and second
largest is 2 when ordered with multiplicity. -/
theorem matching_extremes (hm : 2 ≤ m) :
    Repeated (matching m) 0 ∧ Repeated (matching m) 2 ∧
    ∀ (a : ℝ) (v : EuclideanSpace ℂ (Point m)), ‖v‖ = 1 →
      op (matching m) v = (a:ℂ) • v → 0 ≤ a ∧ a ≤ 2 := by
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,hm⟩
  have hij : i ≠ j := by simp [i,j]
  have hh (s : ℝ) (hs : s^2 = 1) : Repeated (matching m) (1-s) := by
    obtain ⟨hi,hj,ho⟩ := separate_states i j hij s
    exact ⟨_,_,hi,hj,ho,matching_level i hs,matching_level j hs⟩
  exact ⟨by simpa using hh 1 (by norm_num),by simpa only [show (1:ℝ)-(-1)=2 by norm_num] using hh (-1) (by norm_num),
    fun _ _ hv he => matching_range hv he⟩

/-- Fiber probabilities of a common input sum to one. -/
theorem keep_total {W : Type} [Fintype W] [DecidableEq W] (π : V → W) (hs : ‖s‖ = 1) :
    ∑ i, ‖op (keep π i) s‖^2 = 1 := by
  simp_rw [EuclideanSpace.norm_sq_eq,keep_at]
  rw [Finset.sum_comm]
  have ht (v : V) : ∑ i : W, ‖if π v = i then s v else 0‖^2 = ‖s v‖^2 := by
    rw [Finset.sum_eq_single (π v)]
    · rw [ite_eq_left rfl]
    · intro i _ hi
      simp [Ne.symm hi]
    simp
  simp_rw [ht]
  rw [← EuclideanSpace.norm_sq_eq,hs,one_pow]

/-- One edge receives at most 1/m of the norm squared. No choice
of time or rate can make either of its two endpoints easy to find. -/
theorem poor_edge (hm : 0 < m) (x : EuclideanSpace ℂ (Point m)) (hx : ‖x‖ = 1) :
    ∃ i : Fin m, ∀ (j : Fin 2) (γ t : ℝ), fromInput (boxes m 1) (i,j) γ t x ≤ 1/m := by
  have ht := keep_total Prod.fst hx
  have hs : ∃ i : Fin m, ‖op (keep Prod.fst i) x‖^2 ≤ 1/m := by
    by_contra! he
    have hp : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,Finset.mem_univ _⟩
    have hh := Finset.sum_lt_sum_of_nonempty hp (fun i _ => he i)
    rw [ht,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_div_cancel₀ _ (by positivity)] at hh
    exact lt_irrefl _ hh
  obtain ⟨i,hi⟩ := hs
  exact ⟨i,fun j γ t => (component_limit (G := boxes m 1) Prod.fst
    (fun _ _ ha => ha.1) (i,j) γ t x).trans hi⟩

/-- A fixed second-largest Laplacian level by itself gives no
constant-success guarantee from a common starting state. -/
theorem note_eleven (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, Repeated (matching m) 0 ∧ Repeated (matching m) 2 ∧
      ∀ x : EuclideanSpace ℂ (Point m), ‖x‖ = 1 → ∃ i : Fin m,
        ∀ (j : Fin 2) (γ t : ℝ), fromInput (boxes m 1) (i,j) γ t x < ε := by
  filter_upwards [eventually_ge_atTop 2,
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1).eventually
      (gt_mem_nhds he)] with m hm hu
  obtain ⟨h₀,h₂,_⟩ := matching_extremes hm
  refine ⟨h₀,h₂,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := poor_edge (by omega) x hx
  exact ⟨i,fun j γ t => (hi j γ t).trans_lt hu⟩

end Components

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
