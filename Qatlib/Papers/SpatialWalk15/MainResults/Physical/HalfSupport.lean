/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.DirectedEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Selecting one sign of a zero-mean adjacency eigenfunction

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
namespace Boundary
open Regular Forest

variable {V : Type} [Fintype V] [DecidableEq V] {G A : SimpleGraph V} {S T U : Finset V}
variable {i u v w x y : V} {k r n m j s l t L : ℕ} {a b c d h p q ε δ : ℝ}
variable {f g y₀ : V → ℝ}


/-- Positive part of a real vertex function. -/
def plus (f : V → ℝ) (i : V) := max (f i) 0

omit [Fintype V] [DecidableEq V] in
/-- The positive-part contraction in bilinear form. -/
theorem row_contraction (f : V → ℝ) (i j : V) :
    (plus f i-plus f j)^2 ≤ (plus f i-plus f j)*(f i-f j) := by
  unfold plus
  rcases le_total 0 (f i) with hi|hi <;> rcases le_total 0 (f j) with hj|hj
  · rw [max_eq_left hi,max_eq_left hj]
    exact le_of_eq (sq _)
  · rw [max_eq_left hi,max_eq_right hj,sub_zero]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hi hj]
  · rw [max_eq_right hi,max_eq_left hj,zero_sub]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hi hj]
  rw [max_eq_right hi,max_eq_right hj]
  simp

omit [DecidableEq V] in
/-- Positive-part energy bound using the actual eigenvalue. -/
theorem Level.energy_bound (he : Level G f a) (hg : UniformDegree G k) :
    energy G (plus f) ≤ 2*((k:ℝ)-a)*∑ i, plus f i^2 := by
  have ht (i : V) : plus f i*f i = plus f i^2 := by
    unfold plus
    rcases le_total 0 (f i) with hi|hi
    · rw [max_eq_left hi,sq]
    rw [max_eq_right hi]
    simp
  refine (Finset.sum_le_sum fun p _ => row_contraction f p.1 p.2).trans_eq ?_
  rw [he.dirichlet hg]
  simp_rw [ht]

omit [DecidableEq V] in
/-- A nonzero zero-sum real function has positive mass on its
strictly positive vertices. -/
theorem plus_mass (hz : ∑ i, f i = 0) (hf : f ≠ 0) :
    0 < ∑ i, plus f i^2 := by
  have hp : ∃ i, 0 < f i := by
    by_contra! hn
    apply hf
    funext i
    exact (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => hn j)).mp hz i (Finset.mem_univ _)
  obtain ⟨i,hi⟩ := hp
  apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
  exact ⟨i,Finset.mem_univ _,sq_pos_of_pos (lt_of_lt_of_le hi (le_max_left _ _))⟩

/-- At least one of the two sign choices is supported on at most
half the vertices after taking its positive part. -/
theorem Level.small_sign (he : Level G f a) (hz : ∑ i, f i = 0) (hf : f ≠ 0) :
    ∃ g : V → ℝ, Level G g a ∧ 0 < ∑ i, plus g i^2 ∧
      2*(active (plus g)).card ≤ Fintype.card V := by
  have hd : Disjoint (active (plus f)) (active (plus (-f))) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    rw [in_active,plus] at hi hj
    rw [Pi.neg_apply] at hj
    have hh : 0 < f i := lt_of_not_ge fun h => by rw [max_eq_right h] at hi; exact lt_irrefl _ hi
    rw [max_eq_right (neg_nonpos.mpr hh.le)] at hj
    exact lt_irrefl _ hj
  have hh := Finset.card_le_univ (active (plus f) ∪ active (plus (-f)))
  rw [Finset.card_union_of_disjoint hd] at hh
  by_cases ht : 2*(active (plus f)).card ≤ Fintype.card V
  · exact ⟨f,he,plus_mass hz hf,ht⟩
  refine ⟨-f,?_,plus_mass (by simp [hz]) (neg_ne_zero.mpr hf),by omega⟩
  intro i
  simp only [Pi.neg_apply,Finset.sum_neg_distrib,he i,mul_neg]

end Boundary

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
