/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.DecoratedGap
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.OrbitReturn
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Independent letter permutations of the decorated graph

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

/-- Relabel each of the nine coordinates independently. -/
def shuffle (p : Fin 9 → Equiv.Perm (Fin q)) : Equiv.Perm (Base q) where
  toFun x j := p j (x j)
  invFun x j := (p j).symm (x j)
  left_inv x := by funext j; exact (p j).symm_apply_apply _
  right_inv x := by funext j; exact (p j).apply_symm_apply _

/-- A shuffle leaves the internal labels untouched. -/
def lifted (p : Fin 9 → Equiv.Perm (Fin q)) : Equiv.Perm (Base q × Label) :=
  (shuffle p).prodCongr (Equiv.refl Label)

/-- The base graph depends only on equality of the letters. -/
theorem shuffle_base (p : Fin 9 → Equiv.Perm (Fin q)) (x y : Base q) :
    (base q).Adj (shuffle p x) (shuffle p y) ↔ (base q).Adj x y := by
  change (∃ k, p k (x k) ≠ p k (y k) ∧ ∀ j, j ≠ k → p j (x j) = p j (y j)) ↔
    (∃ k, x k ≠ y k ∧ ∀ j, j ≠ k → x j = y j)
  simp only [ne_eq,EmbeddingLike.apply_eq_iff_eq]

/-- Shuffling the base coordinates is a symmetry of the full graph. -/
theorem invariant (p : Fin 9 → Equiv.Perm (Fin q)) :
    relabel (lifted p) (graph q) = graph q := by
  apply fixes_graph
  rintro ⟨x,a⟩ ⟨y,b⟩
  change ((base q).Adj (shuffle p x) (shuffle p y) ∨
    (shuffle p y = shuffle p x ∧ piece.Adj a b)) ↔ _
  rw [shuffle_base,(shuffle p).injective.eq_iff]
  rfl

/-- A constant base word. -/
def repeated (a : Fin q) : Base q := fun _ => a

/-- The selected exceptional set consists of words using a specified letter. -/
def exceptional (a : Fin q) : Finset (Base q × Label) :=
  Finset.univ.filter (fun p => ∃ i, p.1 i = a)

/-- No coordinate uses the letter on the complementary orbit. -/
theorem absent {a : Fin q} {x : Base q} {b : Label} :
    (x,b) ∈ (exceptional a)ᶜ ↔ ∀ j, x j ≠ a := by
  simp [exceptional]

/-- Two base words avoiding a are equivalent by a shuffle fixing
all seven vertices over the constant word a. -/
theorem move_far {a : Fin q} {x y : Base q} (hx : ∀ i, x i ≠ a) (hy : ∀ i, y i ≠ a) :
    ∃ p, shuffle p (repeated a) = repeated a ∧ shuffle p x = y := by
  refine ⟨fun i => Equiv.swap (x i) (y i),?_,?_⟩
  · funext i
    exact Equiv.swap_apply_of_ne_of_ne (hx i).symm (hy i).symm
  funext i
  exact Equiv.swap_apply_left _ _

/-- Equivalence of the full column amplitudes for a fixed internal label. -/
theorem column_permute {a : Fin q} {x y : Base q} (hx : ∀ i, x i ≠ a) (hy : ∀ i, y i ≠ a)
    (b c : Label) (γ t : ℝ) :
    walk (graphWalk (graph q) (repeated a,b) γ) t (ket (repeated a,b)) (x,c) =
      walk (graphWalk (graph q) (repeated a,b) γ) t (ket (repeated a,b)) (y,c) := by
  obtain ⟨p,h₀,h₁⟩ := move_far hx hy
  let e := lifted p
  let i := (repeated a,b)
  have hi : e i = i := Prod.ext h₀ rfl
  have hj : e (x,c) = (y,c) := Prod.ext h₁ rfl
  have hv : walk (graphWalk (relabel e (graph q)) (e i) γ) t (ket (e i)) (e (x,c)) =
      walk (graphWalk (graph q) i γ) t (ket i) (x,c) := by
    rw [Orbit.evolve_ket,Orbit.evolve_ket,generator_relabel,evolution_relabel]
    simp [Matrix.coe_reindexAlgEquiv,Matrix.reindex_apply]
  rw [show relabel e (graph q) = graph q from invariant p,hi,hj] at hv
  exact hv.symm

end Decoration

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
