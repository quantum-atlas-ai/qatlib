/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.Multiplicity
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact specification of a normalized simplex diagram

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m n s d k : ℕ} {i : Label m} {u v : Vertex m} {γ : ℝ}


/-- A normalized color matrix is determined by clique types, multiplicities,
the matching of reverse edges, and the colors carrying the oracle. -/
structure Diagram (s d : ℕ) where
  /-- Number of cliques of each type. -/
  height : Fin s → ℕ
  /-- Clique type of each color. -/
  owner : Fin d → Fin s
  /-- Number of vertices of this color in one clique of its type. -/
  width : Fin d → ℕ
  /-- Color at the opposite end of the unique inter-clique bridge. -/
  mate : Fin d → Fin d
  /-- Marked colors. -/
  red : Finset (Fin d)

/-- Per-clique multiplicities, extended by zero to the other types. -/
def Diagram.line (D : Diagram s d) (i : Fin s) (c : Fin d) :=
  if i = D.owner c then D.width c else 0

/-- Total multiplicity of a color. -/
def Diagram.size (D : Diagram s d) (c : Fin d) := D.height (D.owner c) * D.width c

/-- A diagram realized on the actual simplex, with every normalized class
nonempty. The owner and reverse labels must work for every single vertex. -/
def Realized (D : Diagram s d) (r : Label m → Fin s) (f : Vertex m → Fin d) :=
  Counts r D.height ∧
  (∀ i : Label m, Counts (fun j : Arm i => f ⟨i,j⟩) (D.line (r i))) ∧
  (∀ v, r v.1 = D.owner (f v)) ∧
  (∀ v, f (Simplex.flip v) = D.mate (f v)) ∧
  (∀ c, 0 < D.size c)

/-- Vertices belonging to a collection of color classes. -/
def classes (f : Vertex m → Fin d) (C : Finset (Fin d)) :=
  Finset.univ.filter (fun v => f v ∈ C)

/-- The original, uncompressed marked event of a diagram. -/
def Diagram.marks (D : Diagram s d) (f : Vertex m → Fin d) := classes f D.red

variable {D : Diagram s d} {r : Label m → Fin s} {f : Vertex m → Fin d}

/-- The grouped class sizes are counts of the original ordered pairs. -/
theorem Realized.counts (h : Realized D r f) : Counts f D.size := by
  apply counts_of_sum
  intro g
  rw [Fintype.sum_sigma]
  have he : ∀ i : Label m, (∑ j : Arm i, g (f ⟨i,j⟩)) =
      ∑ c, ((D.line (r i) c):ℂ)*g c := fun i => (h.2.1 i).sum g
  simp only [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_mul,h.1.sum (fun t => (D.line t c:ℂ))]
  simp [Diagram.line,Diagram.size,mul_ite]

/-- Nonempty classes give a representative of every reduced coordinate. -/
theorem Realized.onto (h : Realized D r f) : Function.Surjective f := by
  intro c
  have he := h.2.2.2.2 c
  rw [← h.counts c] at he
  obtain ⟨v,hv⟩ := Finset.card_pos.mp he
  exact ⟨v,(Finset.mem_filter.mp hv).2⟩

/-- Bridge reversal is involutive on the entire diagram. -/
theorem Realized.mate_twice (h : Realized D r f) (c : Fin d) : D.mate (D.mate c) = c := by
  obtain ⟨u,rfl⟩ := h.onto c
  rw [← h.2.2.2.1,← h.2.2.2.1,Simplex.flip_flip]

/-- The two sides of a matched color pair have equal size. -/
theorem Realized.mate_size (h : Realized D r f) (c : Fin d) : D.size (D.mate c) = D.size c := by
  let S := fun i => Finset.univ.filter (fun v => f v = i)
  have he : S (D.mate c) = reverseSet (S c) := by
    ext1 v
    rw [in_reverse]
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,h.2.2.2.1]
    exact ⟨fun e => e ▸ h.mate_twice c, fun e => by rw [← e,h.mate_twice]⟩
  rw [← h.counts (D.mate c),← h.counts c]
  exact (congrArg Finset.card he).trans (reverse_card _)

end Qatlib.Papers.WongMultimark16.Search.Physical
