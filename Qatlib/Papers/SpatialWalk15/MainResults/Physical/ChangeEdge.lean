/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.BranchErrors
public import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact degree changes under deletion and insertion of a labelled edge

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


/-- Unit contribution at one endpoint. -/
def endpoint (i v : V) : ℝ := if i = v then 1 else 0

/-- Deletion of an existing edge decreases the degree at its two
endpoints and nowhere else. -/
theorem erase_degree (he : G.Adj v w) (i : V) :
    valence G i = valence (erase G v w) i + endpoint i v + endpoint i w := by
  let e : EdgeIndex V := ⟨s(v,w),by simpa using he.ne⟩
  have h₁ : bits G e = true := by simpa [bits,e] using he
  have h₂ : bits (erase G v w) e = false := by simp [bits,e,erase]
  let f (A : SimpleGraph V) (a : EdgeIndex V) := if bits A a then incident i a else 0
  have h₃ : ∑ a ∈ Finset.univ.erase e, f G a =
      ∑ a ∈ Finset.univ.erase e, f (erase G v w) a := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have hn : a.val ≠ s(v,w) := fun h => (Finset.mem_erase.mp ha).1 (Subtype.ext h)
    simp [f,bits,erase,hn]
  have h₄ : incident i e = endpoint i v + endpoint i w := by
    by_cases h : i = v
    · subst i
      simp [incident,e,endpoint,he.ne]
    simp [incident,e,endpoint,h]
  rw [degree_bits,degree_bits,← Finset.add_sum_erase Finset.univ (f G) (Finset.mem_univ e),
    ← Finset.add_sum_erase Finset.univ (f (erase G v w)) (Finset.mem_univ e),h₃]
  simp only [f,h₁,h₂,Bool.false_eq_true,ite_false,ite_true,h₄]
  ring

/-- Adjoin the indicated undirected edge. -/
def put (G : SimpleGraph V) (v w : V) := G ⊔ edge v w

omit [Fintype V] [DecidableEq V] in
/-- Adjoining an edge retains all old adjacencies. -/
theorem put_le (G : SimpleGraph V) (v w : V) : G ≤ put G v w := le_sup_left

omit [Fintype V] [DecidableEq V] in
/-- The added edge is present. -/
theorem put_edge (G : SimpleGraph V) (h : v ≠ w) : (put G v w).Adj v w := by
  rw [put,sup_adj,edge_adj]
  exact Or.inr ⟨Or.inl ⟨rfl,rfl⟩,h⟩

omit [Fintype V] [DecidableEq V] in
/-- An insertion at a missing edge can be decoded by erasing it. -/
theorem erase_put (h : ¬ G.Adj v w) : erase (put G v w) v w = G := by
  ext i j
  rw [erase_adj,put,sup_adj,edge_adj,ne_eq (s(i,j)) _,Sym2.eq_iff]
  have hn : ¬ G.Adj w v := fun he => h he.symm
  grind

/-- Degree after adding a missing edge. -/
theorem put_degree (h : ¬ G.Adj v w) (hn : v ≠ w) (i : V) :
    valence (put G v w) i = valence G i + endpoint i v + endpoint i w := by
  simpa only [erase_put h] using erase_degree (put_edge G hn) i

end Regular

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
