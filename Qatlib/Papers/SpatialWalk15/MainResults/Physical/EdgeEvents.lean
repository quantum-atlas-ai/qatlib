/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.SparseWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact probabilities of prescribed finite edge patterns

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
variable {x z b d a t : ℝ} {ι : Type} [Fintype ι]

/-- Probability that all bits of a fixed edge set are present. Other
edges are unconstrained. -/
theorem all_bits (p : unitInterval) (S : Finset (EdgeIndex V)) :
    chance p {G : SimpleGraph V | ∀ e ∈ S, bits G e = true} = (p:ℝ)^S.card := by
  let f := fun e : EdgeIndex V => fun b : Bool => if e ∈ S → b = true then (1:ℝ) else 0
  have he : ∀ G : SimpleGraph V, (if (∀ e ∈ S, bits G e = true) then (1:ℝ) else 0) =
      ∏ e, f e (bits G e) := by
    intro G
    by_cases hh : ∀ e ∈ S, bits G e = true
    · rw [ite_eq_left hh]
      exact (Finset.prod_eq_one fun e _ => ite_eq_left (hh e)).symm
    rw [ite_eq_right hh]
    push Not at hh
    obtain ⟨e,h₁,h₂⟩ := hh
    exact (Finset.prod_eq_zero (Finset.mem_univ e)
      (show f e (bits G e) = 0 from ite_eq_right (fun h => h₂ (h h₁)))).symm
  have ht : ∀ e, (p:ℝ)*f e true+(1-p:ℝ)*f e false = if e ∈ S then (p:ℝ) else 1 := by
    intro e
    by_cases hm : e ∈ S <;> simp [f,hm]
  rw [chance_mean]
  refine Eq.trans (b := mean p (fun G => ∏ e, f e (bits G e))) ?_ ?_
  · apply congrArg (mean p)
    funext G
    rw [← he]
    simp only [Set.mem_ofPred_eq]
    split <;> rfl
  rw [independent_edges p f]
  simp_rw [ht]
  rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.prod_const]

/-- One prescribed edge has probability at most p, with strict
inequality possible at a repeated vertex. -/
theorem one_edge (p : unitInterval) (i j : V) :
    chance p {G : SimpleGraph V | G.Adj i j} ≤ (p:ℝ) := by
  by_cases h : i = j
  · subst j
    simpa [chance] using p.2.1
  let e : EdgeIndex V := ⟨s(i,j),by simpa using h⟩
  have he := all_bits p ({e} : Finset (EdgeIndex V))
  simpa [bits,e] using he.le

/-- Two prescribed distinct edges have joint probability p². -/
theorem two_edges (p : unitInterval) {i j k : V} (h : i ≠ k) :
    chance p {G : SimpleGraph V | G.Adj i j ∧ G.Adj j k} ≤ (p:ℝ)^2 := by
  by_cases ha : i = j
  · subst j
    simp [chance]
    exact sq_nonneg _
  by_cases hb : j = k
  · subst k
    simp [chance]
    exact sq_nonneg _
  let e : EdgeIndex V := ⟨s(i,j),by simpa using ha⟩
  let f : EdgeIndex V := ⟨s(j,k),by simpa using hb⟩
  have hh : e ≠ f := by
    intro he
    have ht : s(i,j) = s(j,k) := congrArg Subtype.val he
    simp [ha,h] at ht
  have hu := all_bits p ({e,f} : Finset (EdgeIndex V))
  simp only [Finset.card_insert_of_notMem (by simpa using hh : e ∉ ({f}:Finset _)),
    Finset.card_singleton] at hu
  simpa [bits,e,f] using hu.le

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
