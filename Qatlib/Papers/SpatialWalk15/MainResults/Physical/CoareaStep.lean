/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ExpansionLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Layer decomposition of a nonnegative vertex function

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


/-- Vertices of strictly positive weight. -/
def active (f : V → ℝ) := Finset.univ.filter fun i => 0 < f i

/-- Remove a common amount from the positive entries, leaving
the other entries at zero. -/
def peel (f : V → ℝ) (a : ℝ) (i : V) := if 0 < f i then f i-a else 0

/-- Total downward variation over directed edges. -/
def variation (G : SimpleGraph V) (f : V → ℝ) :=
  ∑ p ∈ arrows G Finset.univ Finset.univ, max (f p.1 - f p.2) 0

omit [DecidableEq V] in
/-- A positive weight characterizes the support. -/
theorem in_active : i ∈ active f ↔ 0 < f i := by simp [active]

omit [DecidableEq V] in
/-- For nonempty support one can remove the minimum positive value.
The remainder is nonnegative with strictly smaller support. -/
theorem peel_minimum (hn : (active f).Nonempty) :
    ∃ a : ℝ, 0 < a ∧ (∀ i, 0 < f i → a ≤ f i) ∧
      (∀ i, 0 ≤ peel f a i) ∧ (active (peel f a)).card < (active f).card := by
  obtain ⟨i,hi,hl⟩ := Finset.exists_min_image (active f) f hn
  have hu := in_active.mp hi
  refine ⟨f i,hu,fun j h => hl j (in_active.mpr h),?_,?_⟩
  · intro j
    rw [peel]
    split
    · next h => exact sub_nonneg.mpr (hl j (in_active.mpr h))
    exact le_rfl
  apply Finset.card_lt_card
  constructor
  · intro j hj
    rw [in_active,peel] at hj
    rw [in_active]
    split at hj
    · assumption
    exact (lt_irrefl _ hj).elim
  intro h
  have hh := in_active.mp (h hi)
  rw [peel,ite_eq_left hu,sub_self] at hh
  exact (lt_irrefl _ hh).elim

omit [DecidableEq V] in
/-- Subtracting a layer changes the total vertex mass by the
layer height times its size. -/
theorem peel_mass (hf : ∀ i, 0 ≤ f i) (a : ℝ) :
    ∑ i, f i = (∑ i, peel f a i)+(active f).card*a := by
  have he (i) : f i = peel f a i + (if 0 < f i then a else 0) := by
    rw [peel]
    split <;> linarith [hf i]
  rw [Finset.sum_congr rfl (fun i _ => he i),Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,active]

omit [Fintype V] [DecidableEq V] in
/-- Only an edge leaving the positive support loses variation. -/
theorem peel_row (hf : ∀ i, 0 ≤ f i) (hl : ∀ i, 0 < f i → a ≤ f i) (i j : V) :
    max (f i-f j) 0 = max (peel f a i-peel f a j) 0 +
      (if 0 < f i ∧ ¬ 0 < f j then a else 0) := by
  by_cases hi : 0 < f i
  · by_cases hj : 0 < f j
    · simp [peel,hi,hj]
    have hz : f j = 0 := by linarith [hf j]
    rw [peel,peel,ite_eq_left hi,ite_eq_right hj,ite_eq_left ⟨hi,hj⟩,hz,sub_zero,sub_zero,
      max_eq_left hi.le,max_eq_left (sub_nonneg.mpr (hl _ hi))]
    ring
  have hz : f i = 0 := by linarith [hf i]
  have hu : 0 ≤ peel f a j := by
    rw [peel]
    split
    · next h => exact sub_nonneg.mpr (hl j h)
    exact le_rfl
  rw [peel,ite_eq_right hi,ite_eq_right (fun h => hi h.1),hz,
    max_eq_right (by linarith [hf j]),max_eq_right (by linarith),add_zero]

/-- Exact decomposition into a smaller-support variation and a cut. -/
theorem peel_variation (G : SimpleGraph V) (hf : ∀ i, 0 ≤ f i)
    (hl : ∀ i, 0 < f i → a ≤ f i) :
    variation G f = variation G (peel f a) + cut G (active f)*a := by
  have he : (arrows G Finset.univ Finset.univ).filter
      (fun p => 0 < f p.1 ∧ ¬ 0 < f p.2) = arrows G (active f) (active f)ᶜ := by
    ext ⟨i,j⟩
    simp only [Finset.mem_filter,mem_arrows, in_active,Finset.mem_compl,Finset.mem_univ]
    tauto
  rw [variation,Finset.sum_congr rfl (fun p _ => peel_row hf hl p.1 p.2),
    Finset.sum_add_distrib,← Finset.sum_filter,he,Finset.sum_const,nsmul_eq_mul,
    variation,cut]

end Boundary

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
