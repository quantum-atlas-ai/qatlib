/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.BranchData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Passing from vertex degree to branching error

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


/-- Relative error of the actual number of children at v. -/
def excess (G : SimpleGraph V) (i : V) (r : ℕ) (d : ℝ) (v : V) :=
  ((children G i r v).card:ℝ)/d-1

omit [DecidableEq V] in
/-- Children are always a subset of the neighbors. -/
theorem child_subset (G : SimpleGraph V) (i v : V) (r : ℕ) :
    children G i r v ⊆ G.neighborFinset v := by
  intro w hw
  rw [mem_neighborFinset]
  exact (child_iff.mp hw).2

omit [DecidableEq V] in
/-- Uniform coarse upper bound on the number of children. -/
theorem Accurate.child_cap (h : Accurate G d η) (i v : V) (r : ℕ) :
    ((children G i r v).card:ℝ) ≤ 2*d :=
  (Nat.cast_le.mpr (Finset.card_le_card (child_subset G i v r))).trans
    ((neighbor_count _ _).le.trans (h.capped v))

/-- At a nonroot the parent contributes exactly one to the degree. -/
theorem LocalTree.child_card (h : LocalTree G i R) (hr : r+1 ≤ R)
    (hv : v ∈ layer G i (r+1)) :
    ((children G i (r+1) v).card:ℝ) = valence G v-1 := by
  have he : parent G i r v ∈ G.neighborFinset v := by
    rw [mem_neighborFinset]
    exact (parent_spec hv).2.symm
  have hu := Finset.card_erase_add_one he
  rw [h.children_eq hr hv,← neighbor_count]
  exact eq_sub_of_add_eq (by exact_mod_cast hu)

/-- The branch error is uniformly first order. -/
theorem Accurate.excess_bound (h : Accurate G d η) (g : LocalTree G i R)
    (hr : r ≤ R) (hv : v ∈ layer G i r) : |excess G i r d v| ≤ 3*η := by
  have hd := h.positive
  have he := abs_le.mp (h.single v)
  have hh := mul_le_mul_of_nonneg_right (show η^2 ≤ η by nlinarith [h.small,h.tol]) hd.le
  rw [excess,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,
    le_div_iff₀ hd,div_le_iff₀ hd]
  cases r with
  | zero =>
    rw [layer_zero,Finset.mem_singleton] at hv
    subst v
    rw [root_children,neighbor_count]
    constructor <;> linarith [h.one]
  | succ r =>
    rw [g.child_card hr hv]
    constructor <;> linarith [h.one]

/-- Removing the parent still leaves a quadratic signed error after
averaging over the original degrees of the children. -/
theorem Accurate.child_sum (h : Accurate G d η) (g : LocalTree G i R)
    (hr : r ≤ R) (hv : v ∈ layer G i r) :
    |∑ w ∈ children G i r v, (valence G w-d)| ≤ 6*η^2*d^2 := by
  have hp := h.positive
  cases r with
  | zero =>
    rw [layer_zero,Finset.mem_singleton] at hv
    subst v
    rw [root_children]
    exact (h.signed _).trans (by nlinarith [mul_nonneg (sq_nonneg η) (sq_nonneg d)])
  | succ r =>
    have he : parent G i r v ∈ G.neighborFinset v := by
      rw [mem_neighborFinset]
      exact (parent_spec hv).2.symm
    rw [g.children_eq hr hv]
    have hu := Finset.sum_erase_add _ (fun w => valence G w-d) he
    have hl := abs_le.mp (h.signed v)
    have hf := abs_le.mp (h.single (parent G i r v))
    rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_right h.one hp.le,
      mul_le_mul_of_nonneg_right h.small hp.le]

/-- Cancellation one layer lower. This extra power of η is used in
resolving the root degree to within a sub-fluctuation interval. -/
theorem Accurate.signed_excess (h : Accurate G d η) (g : LocalTree G i R)
    (hr : r+1 ≤ R) (hv : v ∈ layer G i r) :
    |∑ w ∈ children G i r v, excess G i (r+1) d w| ≤ 8*η^2*d := by
  have he : ∑ w ∈ children G i r v, excess G i (r+1) d w =
      ((∑ w ∈ children G i r v, (valence G w-d)) - (children G i r v).card) / d := by
    have hp := h.positive
    have hu : ((children G i r v).card:ℝ) = ∑ _w ∈ children G i r v, (1:ℝ) := by simp
    rw [hu,← Finset.sum_sub_distrib,Finset.sum_div]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [excess,g.child_card hr (child_iff.mp hw).1]
    field_simp
    ring
  have hd := h.positive
  rw [he,abs_div,abs_of_pos hd,div_le_iff₀ hd]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (children G i r v).card)]
  linarith [h.child_sum g (by omega) hv,h.child_cap i v r,mul_le_mul_of_nonneg_right h.one hd.le]

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
