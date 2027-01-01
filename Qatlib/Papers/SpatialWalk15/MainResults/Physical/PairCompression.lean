/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Middle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact compression for the two-site protocol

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

variable {G : SimpleGraph V} [DecidableRel G.Adj]

variable {l i j : V} {D : Finset V}

/-- Edges entering the complement are unaltered by the potentials. -/
theorem pair_entry (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℝ)
    (k : V) (hl : l ∈ ({i,j} : Finset V)ᶜ) :
    transferMatrix G i j d k l = -((d⁻¹:ℝ):ℂ) * (G.adjMatrix ℝ k l:ℂ) := by
  have hn : l ≠ i ∧ l ≠ j := by simpa using hl
  rw [transferMatrix,Matrix.neg_apply,Matrix.add_apply,graph_entry,ends,Matrix.add_apply,mark,
    mark,Matrix.diagonal_apply,Matrix.diagonal_apply,adjMatrix_apply]
  by_cases he : k = l
  · subst k
    simp [hn.1,hn.2]
  by_cases ha : G.Adj k l <;> simp [he,ha]

/-- Either endpoint reads a row sum weighted by its own degree. -/
theorem pair_row (d : ℝ) (he : ¬ G.Adj i j) :
    ⟪ket i,op (transferMatrix G i j d) (outside {i,j})⟫_ℂ =
      ((ρ ({i,j} : Finset V)ᶜ.card * (-d⁻¹) * valence G i:ℝ):ℂ) := by
  apply central_row
  · intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · simp
    exact he
  intro k hk
  rw [Complex.ofReal_neg]
  exact pair_entry G d i hk

/-- The three independent off-diagonal entries and three diagonal
entries in the ordered directions i, outside, j. -/
theorem pair_compression (d : ℝ) (hi : i ≠ j) (he : ¬ G.Adj i j) :
    let H := transferMatrix G i j d
    let S : Finset V := {i,j}
    let a := ρ (Fintype.card V - 2)
    ⟪ket i,op H (ket i)⟫_ℂ = -1 ∧
    ⟪ket j,op H (ket j)⟫_ℂ = -1 ∧
    ⟪ket i,op H (ket j)⟫_ℂ = 0 ∧
    ⟪ket i,op H (outside S)⟫_ℂ = ((a * (-d⁻¹) * valence G i:ℝ):ℂ) ∧
    ⟪ket j,op H (outside S)⟫_ℂ = ((a * (-d⁻¹) * valence G j:ℝ):ℂ) ∧
    ⟪outside S,op H (outside S)⟫_ℂ =
      ((-d⁻¹ * internalCount G S / Sᶜ.card:ℝ):ℂ) := by
  have hc : ({i,j} : Finset V)ᶜ.card = Fintype.card V - 2 := by
    simp [Finset.card_compl,hi]
    omega
  refine ⟨?_,?_,?_,?_,?_,central_diagonal fun k _ _ hl => pair_entry G d k hl⟩
  · simp [read_site,transferMatrix,graph_entry,ends,mark,hi]
  · simp [read_site,transferMatrix,graph_entry,ends,mark,hi.symm]
  · simp [read_site,transferMatrix,graph_entry,ends,mark,hi,he]
  · rw [← hc]
    exact pair_row d he
  have hr := pair_row d (show ¬ G.Adj j i from fun e => he e.symm)
  rw [Finset.pair_comm j i,hc,transferMatrix,ends_comm j i] at hr
  exact hr

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
