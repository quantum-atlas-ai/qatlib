/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ResponsePair
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A regular seven-vertex decoration with two different local return laws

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

/-- A triangle and a bipartite square. -/
abbrev Label := Fin 3 ⊕ (Bool × Fin 2)

/-- The distinguished triangle vertex. -/
def first : Label := .inl 0

/-- The distinguished square vertex. -/
def second : Label := .inr (false,0)

/-- Local adjacency does not mix the two summands. -/
def localEdge : Label → Label → Prop
  | .inl i,.inl j => i ≠ j
  | .inr (b,_),.inr (c,_) => b ≠ c
  | _,_ => False

/-- The simple local graph. -/
def piece : SimpleGraph Label where
  Adj := localEdge
  symm := ⟨by
    rintro (i|⟨i,x⟩) (j|⟨j,y⟩) h <;> simp_all [localEdge,ne_comm]⟩
  loopless := ⟨by rintro (i|⟨i,x⟩) <;> simp [localEdge]⟩

/-- Sum over just the edges inside the seven-vertex part. -/
def internal (f : Label → ℂ) (i : Label) :=
  ∑ j ∈ piece.neighborFinset i, f j

/-- The local operator is the ordinary adjacency operator. -/
theorem inside (f : Label → ℂ) (i : Label) :
    internal f i = (piece.adjMatrix ℂ *ᵥ f) i := by
  rw [adjMatrix_mulVec_apply,internal]

/-- The triangle row contains all the other triangle labels. -/
theorem internal_triangle (f : Label → ℂ) (i : Fin 3) :
    internal f (.inl i) = (∑ j : Fin 3, f (.inl j)) - f (.inl i) := by
  rw [internal,SimpleGraph.neighborFinset_eq_filter,Finset.sum_filter,Fintype.sum_sum_type]
  fin_cases i <;> simp [piece,localEdge,Fin.sum_univ_succ] <;> ring

/-- The square row contains the two labels on the opposite side. -/
theorem internal_square (f : Label → ℂ) (b : Bool) (i : Fin 2) :
    internal f (.inr (b,i)) = ∑ j : Fin 2, f (.inr (!b,j)) := by
  rw [internal,SimpleGraph.neighborFinset_eq_filter,Finset.sum_filter,Fintype.sum_sum_type]
  cases b <;> simp [piece,localEdge,Fintype.sum_prod_type]

/-- Every row has exactly two edges. -/
theorem internal_ones (i : Label) : internal (fun _ => 1) i = 2 := by
  rcases i with i|⟨b,i⟩
  · rw [internal_triangle]
    norm_num
  rw [internal_square]
  norm_num

/-- Inside the piece all degrees are equal. -/
theorem piece_regular : piece.IsRegularOfDegree 2 := by
  intro i
  have he := internal_ones i
  rw [internal,Finset.sum_const,nsmul_eq_mul,mul_one,card_neighborFinset_eq_degree] at he
  exact_mod_cast he

end Decoration

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
