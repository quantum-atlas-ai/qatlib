/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoOffsets
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Disjoint banks of three groups of leaf labels

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace EchoFamily

variable {a r : ℕ}


/-- A choice of one leaf out of each of three groups. -/
abbrev Triple (a : ℕ) := Fin 3 → Fin a

/-- Total number of leaves in the two banks. -/
abbrev size (a : ℕ) := 3*a+3*a

/-- The number of terms in each bank grows cubically. -/
theorem triple_card (a : ℕ) : Fintype.card (Triple a) = a^3 := by
  simp [Triple]

/-- Give each labelled leaf its own position, indexed from zero. -/
def addr (b : Bool) (j : Fin 3) (i : Fin a) : Fin (size a) :=
  let p := finProdFinEquiv (j,i)
  if b then ⟨3*a+p.val, by unfold size; omega⟩ else ⟨p.val, by unfold size; omega⟩

/-- Reading a position recovers the bank, group and within-group index. -/
theorem addr_eq {b c : Bool} {j l : Fin 3} {i k : Fin a} :
    addr b j i = addr c l k ↔ b=c ∧ j=l ∧ i=k := by
  refine ⟨fun h => ?_,by rintro ⟨rfl,rfl,rfl⟩; rfl⟩
  have hx := congrArg Fin.val h
  have hi := (finProdFinEquiv (j,i)).isLt
  have hk := (finProdFinEquiv (l,k)).isLt
  have hh : b = c ∧ (finProdFinEquiv (j,i)).val = (finProdFinEquiv (l,k)).val := by
    cases b <;> cases c <;> simp only [addr,ite_true,Bool.false_eq_true,ite_false] at hx
    · exact ⟨rfl,hx⟩
    · omega
    · omega
    · exact ⟨rfl,Nat.add_left_cancel hx⟩
  exact ⟨hh.1,Prod.mk.inj (finProdFinEquiv.injective (Fin.ext hh.2))⟩

/-- The unordered spectator set corresponding to a triple. -/
def tags (b : Bool) (p : Triple a) :=
  Finset.univ.image fun j => addr b j (p j)

/-- Exactly one labelled leaf from each of the three groups occurs. -/
theorem tags_card (b : Bool) (p : Triple a) : (tags b p).card = 3 := by
  rw [tags,Finset.card_image_of_injective _ (by
    intro i j h
    exact (addr_eq.mp h).2.1)]
  simp

/-- Containment of triples forces identical labels, even across banks. -/
theorem tags_subset {b c : Bool} {p q : Triple a} :
    tags b p ⊆ tags c q ↔ b=c ∧ p=q := by
  refine ⟨fun h => ?_,by rintro ⟨rfl,rfl⟩; exact Finset.Subset.refl _⟩
  have hh (j : Fin 3) : b=c ∧ p j = q j := by
    obtain ⟨l,_,he⟩ := Finset.mem_image.mp
      (h (Finset.mem_image_of_mem (fun i => addr b i (p i)) (Finset.mem_univ j)))
    obtain ⟨hb,rfl,hp⟩ := addr_eq.mp he.symm
    exact ⟨hb,hp⟩
  exact ⟨(hh 0).1,funext fun j => (hh j).2⟩

end EchoFamily

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
