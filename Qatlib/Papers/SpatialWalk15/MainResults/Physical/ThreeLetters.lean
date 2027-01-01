/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.TransitiveRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The Hamming graph on length-three words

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
namespace Hamming

variable {q r k : ℕ} {a b c d ε γ t : ℝ}


/-- Three letters from an alphabet of size q. -/
abbrev Word (q : ℕ) := Fin q × Fin q × Fin q

/-- Adjacent words differ at exactly one coordinate. -/
def graph (q : ℕ) : SimpleGraph (Word q) where
  Adj i j := i ≠ j ∧ (j.2 = i.2 ∨ (j.1 = i.1 ∧ j.2.2 = i.2.2) ∨
    (j.1 = i.1 ∧ j.2.1 = i.2.1))
  symm := ⟨by
    intro i j h
    exact ⟨h.1.symm,h.2.imp Eq.symm (fun e => e.imp
      (fun u => ⟨u.1.symm,u.2.symm⟩) (fun u => ⟨u.1.symm,u.2.symm⟩))⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The graph order is cubic in the alphabet size. -/
theorem order (q : ℕ) : Fintype.card (Word q) = q^3 := by
  simp only [Word,Fintype.card_prod,Fintype.card_fin]
  ring

/-- The graph degree used in the physical jumping rate. -/
def valency (q : ℕ) := 3*(q-1)

/-- Independent permutations of the three letters in each word. -/
def letters (α β γ : Equiv.Perm (Fin q)) : Equiv.Perm (Word q) :=
  α.prodCongr (β.prodCongr γ)

/-- Relabeling the alphabet separately in each position fixes the graph. -/
theorem symmetry (α β γ : Equiv.Perm (Fin q)) :
    relabel (letters α β γ) (graph q) = graph q := by
  apply fixes_graph
  intro i j
  change ((letters α β γ i ≠ letters α β γ j) ∧ _) ↔ _
  rw [ne_eq,(letters α β γ).injective.eq_iff]
  simp [graph,letters,Prod.map,Prod.ext_iff]

/-- Transitivity at all graph orders. -/
theorem transitive (q : ℕ) : SiteSymmetric (graph q) := by
  intro i j
  refine ⟨letters (Equiv.swap i.1 j.1) (Equiv.swap i.2.1 j.2.1)
    (Equiv.swap i.2.2 j.2.2),?_,symmetry _ _ _⟩
  simp [letters,Prod.map]

/-- The words sharing at least one coordinate with the mark. -/
def near (i : Word q) : Finset (Word q) :=
  Finset.univ.filter fun j => j.1 = i.1 ∨ j.2.1 = i.2.1 ∨ j.2.2 = i.2.2

/-- Membership criterion for the exceptional set. -/
theorem is_near (i j : Word q) : j ∈ near i ↔
    j.1 = i.1 ∨ j.2.1 = i.2.1 ∨ j.2.2 = i.2.2 := by simp [near]

/-- The complement is one orbit under permutations preserving the mark. -/
theorem orbit (i : Word q) (j : Word q) (hj : j ∉ near i) (u : Word q) (hu : u ∉ near i) :
    ∃ e : Equiv.Perm (Word q), e i = i ∧ e j = u ∧ relabel e (graph q) = graph q := by
  simp only [is_near,not_or] at hj hu
  refine ⟨letters (Equiv.swap j.1 u.1) (Equiv.swap j.2.1 u.2.1)
    (Equiv.swap j.2.2 u.2.2),?_,?_,symmetry _ _ _⟩
  · simp [letters,Prod.map,Equiv.swap_apply_of_ne_of_ne (Ne.symm hj.1) (Ne.symm hu.1),
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hj.2.1) (Ne.symm hu.2.1),
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hj.2.2) (Ne.symm hu.2.2)]
  simp [letters,Prod.map]

end Hamming

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
