/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ExpandGraph
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Hamming base with nine coordinates and a growing alphabet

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

/-- Base vertices of the large regular graph. -/
abbrev Base (q : ℕ) := Fin 9 → Fin q

/-- Agreement outside one specified coordinate. -/
def sameOff (k : Fin 9) (u v : Base q) := ∀ j, j ≠ k → u j = v j

/-- The base graph changes one coordinate. -/
def base (q : ℕ) : SimpleGraph (Base q) where
  Adj u v := ∃ k, u k ≠ v k ∧ sameOff k u v
  symm := ⟨by
    rintro u v ⟨k,hn,he⟩
    exact ⟨k,Ne.symm hn,fun j hj => (he j hj).symm⟩⟩
  loopless := ⟨by rintro u ⟨k,hn,_⟩; exact hn rfl⟩

/-- The final graph joins neighboring fibers by all possible edges. -/
def graph (q : ℕ) := expanded (base q)

/-- The total number of vertices. -/
def size (q : ℕ) := q^9*7

/-- Degree of every vertex of the final graph. -/
def valency (q : ℕ) := 7*(9*(q-1))+2

/-- Exact order, with all seven labels counted. -/
theorem card (q : ℕ) : Fintype.card (Base q × Label) = size q := by
  rw [size,Fintype.card_prod,seven]
  simp [Base]

/-- Index set for changing one letter, omitting no-op replacements. -/
def changes (u : Base q) : Finset (Fin 9 × Fin q) :=
  Finset.univ.filter fun p => p.2 ≠ u p.1

/-- A genuine change gives an adjacent word. -/
theorem next_word {u : Base q} {p : Fin 9 × Fin q} (hp : p ∈ changes u) :
    update u p.1 p.2 ∈ (base q).neighborFinset u := by
  rw [mem_neighborFinset]
  have hn : p.2 ≠ u p.1 := (Finset.mem_filter.mp hp).2
  exact ⟨p.1,by rw [update_self]; exact hn.symm,fun _ h => (update_of_ne h _ _).symm⟩

/-- Each neighbor has only one code. -/
theorem change_inj {u : Base q} {p b : Fin 9 × Fin q} (hp : p ∈ changes u)
    (he : update u p.1 p.2 = update u b.1 b.2) : p = b := by
  have hv := congrFun he p.1
  rw [update_self] at hv
  have hi : p.1 = b.1 := by
    by_contra hn
    rw [update_of_ne hn] at hv
    exact (Finset.mem_filter.mp hp).2 hv
  rw [hi,update_self] at hv
  exact Prod.ext hi hv

/-- The sum over base neighbors enumerates exactly the allowed updates. -/
theorem neighbors_eq (f : Base q → ℂ) (u : Base q) :
    neighbors (base q) f u = ∑ p ∈ changes u, f (update u p.1 p.2) := by
  symm
  unfold neighbors
  refine Finset.sum_bij (fun p _ => update u p.1 p.2) (fun _ hp => next_word hp)
    (fun _ hp _ _ he => change_inj hp he) ?_ (fun _ _ => rfl)
  intro v hv
  rw [mem_neighborFinset] at hv
  obtain ⟨k,hk,ht⟩ := hv
  refine ⟨(k,v k),Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm hk⟩,?_⟩
  change update u k (v k) = v
  funext j
  by_cases hj : j = k
  · rw [hj,update_self]
  rw [update_of_ne hj,ht j hj]

/-- The nine full coordinate sums include exactly nine copies of
the original vertex. -/
theorem line_sums (f : Base q → ℂ) (u : Base q) :
    neighbors (base q) f u+9*f u =
      ∑ i : Fin 9, ∑ a : Fin q, f (update u i a) := by
  have he (i : Fin 9) : (∑ a : Fin q, if a ≠ u i then f (update u i a) else 0) + f u =
      ∑ a : Fin q, f (update u i a) := by
    rw [← Finset.sum_filter,
      show Finset.univ.filter (fun a => a ≠ u i) = Finset.univ.erase (u i) by ext; simp]
    have ht := Finset.sum_erase_add Finset.univ (fun a => f (update u i a))
      (Finset.mem_univ (u i))
    simpa only [Function.update_eq_self] using ht
  have ht := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => he i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at ht
  rw [neighbors_eq,changes,Finset.sum_filter,Fintype.sum_prod_type]
  exact ht

end Decoration

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
