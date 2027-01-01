/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.PieceResponse
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Replacing vertices by regular seven-vertex graphs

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
variable {G : SimpleGraph V} {α β : Label} {f : V × Label → ℂ}

/-- All edges between neighboring parts are present. Inside a
single part only the triangle and square edges are present. -/
def expanded (G : SimpleGraph V) : SimpleGraph (V × Label) where
  Adj u v := G.Adj u.1 v.1 ∨ (v.1 = u.1 ∧ piece.Adj u.2 v.2)
  symm := ⟨fun _ _ h => h.imp (fun e => e.symm) (fun e => ⟨e.1.symm,e.2.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun e => e.ne rfl) (fun e => e.2.ne rfl)⟩

/-- Collapse the seven coordinates above each base vertex. -/
def totals (f : V × Label → ℂ) (i : V) := ∑ a, f (i,a)

/-- Original sum of values at neighbors in the base graph. -/
def neighbors (G : SimpleGraph V) (g : V → ℂ) (i : V) :=
  ∑ j ∈ G.neighborFinset i, g j

/-- There are seven labels, split into components of size three and four. -/
theorem seven : Fintype.card Label = 7 := by simp [Label]

/-- Exact separation into a base contribution, independent of the
recipient label, and the two neighbors inside the current fiber. -/
theorem expanded_action (G : SimpleGraph V) (f : V × Label → ℂ) (i : V) (a : Label) :
    ((expanded G).adjMatrix ℂ *ᵥ f) (i,a) =
      neighbors G (totals f) i + internal (fun z => f (i,z)) a := by
  have ht (j : V) :
      (∑ b : Label, if (expanded G).Adj (i,a) (j,b) then f (j,b) else 0) =
      (if G.Adj i j then totals f j else 0) +
        (if j = i then internal (fun z => f (i,z)) a else 0) := by
    by_cases h : j = i
    · subst j
      simp [expanded,internal,SimpleGraph.neighborFinset_eq_filter,Finset.sum_filter]
    by_cases hh : G.Adj i j <;> simp [expanded,totals,h,hh]
  rw [adjMatrix_mulVec_apply,SimpleGraph.neighborFinset_eq_filter,Finset.sum_filter,
    Fintype.sum_prod_type]
  simp_rw [ht]
  rw [Finset.sum_add_distrib,neighbors,SimpleGraph.neighborFinset_eq_filter,
    Finset.sum_filter,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _)]

/-- The actual degree after the seven-way expansion. -/
theorem expanded_regular (hg : G.IsRegularOfDegree k) :
    (expanded G).IsRegularOfDegree (7*k+2) := by
  rintro ⟨i,a⟩
  have he := expanded_action G (fun _ => 1) i a
  rw [adjMatrix_mulVec_apply,internal_ones,neighbors] at he
  simp only [totals,Finset.sum_const,Finset.card_univ,seven,nsmul_eq_mul,mul_one,
    card_neighborFinset_eq_degree,hg i] at he
  exact_mod_cast (by simpa [mul_comm] using he :
    ((expanded G).degree (i,a):ℂ) = 7*(k:ℂ)+2)

/-- Total action of the internal rows on each fiber. -/
theorem total_internal (f : Label → ℂ) :
    ∑ a, internal f a = 2*∑ a, f a := by
  have ht : ∀ a b, piece.Adj a b ↔ piece.Adj b a := fun _ _ => piece.adj_comm _ _
  simp only [internal,SimpleGraph.neighborFinset_eq_filter,Finset.sum_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [fun j => ht j i]
  rw [← Finset.sum_filter,← SimpleGraph.neighborFinset_eq_filter,
    Finset.sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree,piece_regular,Nat.cast_ofNat]

end Decoration

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
