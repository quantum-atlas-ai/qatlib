/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.OrderedFilters.Normalized
public import Qatlib.Papers.QImagTime19.MainResults.BackwardTest
public import Qatlib.Papers.QImagTime19.MainResults.ProductClustering

@[expose] public section

/-!
# Locality of Heisenberg filter perturbations on the original wires
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FilterSupport

open Matrix Finset LocalSupport LocalFilter
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.FilterDeletion (Laws active neighbors)
open Qatlib.Papers.QImagTime19.MainResults.OrderedFilters (run ratio)

variable {ι : Type} [DecidableEq ι] {N : ℕ} {S T : Finset (Fin N)}
  {P D U : Finset ι} {γ : List ι} {s : ι → Finset (Fin N)}
  {ψ : State (Bits N)}

/-- Operators on the physical register of N qubits. -/
abbrev Op (N : ℕ) := Matrix (Bits N) (Bits N) ℂ

variable {A B F : Op N}

theorem identity (S : Finset (Fin N)) : Supported S 1 :=
  ⟨1,(lift_one _).symm⟩

theorem multiply (ha : Supported S A) (hb : Supported S B) : Supported S (A*B) := by
  obtain ⟨X,rfl⟩ := ha
  obtain ⟨Y,rfl⟩ := hb
  exact ⟨X*Y,lift_mul _ _ _⟩

theorem subtract (ha : Supported S A) (hb : Supported S B) : Supported S (A-B) := by
  obtain ⟨X,rfl⟩ := ha
  obtain ⟨Y,rfl⟩ := hb
  exact ⟨X-Y,(map_sub (insertion (splitSites S)) X Y).symm⟩

theorem add (ha : Supported S A) (hb : Supported S B) : Supported S (A+B) := by
  obtain ⟨X,rfl⟩ := ha
  obtain ⟨Y,rfl⟩ := hb
  exact ⟨X+Y,(map_add (insertion (splitSites S)) X Y).symm⟩

theorem adjoint (ha : Supported S A) : Supported S Aᴴ := by
  obtain ⟨X,rfl⟩ := ha
  exact ⟨Xᴴ,lift_adjoint _ _⟩

theorem commute (ha : Supported S A) (hb : Supported T B) (hd : Disjoint S T) :
    A*B = B*A := by
  obtain ⟨X,rfl⟩ := BackwardTest.as_exterior hd ha
  obtain ⟨Y,rfl⟩ := hb
  exact (FilterIdentity.disjoint _ _ _).eq

/-- A local linear perturbation preserves any containing support
and leaves either order of a disjoint factor unchanged. -/
structure Local (S : Finset (Fin N)) (V : Op N → Op N) : Prop where
  /-- The action on an operator with a larger prescribed support. -/
  closed : ∀ T, S ⊆ T → ∀ X, Supported T X → Supported T (V X)
  /-- An exterior factor may remain on the left. -/
  first : ∀ T, Disjoint S T → ∀ X Y, Supported T X → V (X*Y) = X * V Y
  /-- An exterior factor may remain on the right. -/
  last : ∀ T, Disjoint S T → ∀ X Y, Supported T Y → V (X*Y) = V X * Y

/-- One Heisenberg step minus its unchanged branch. -/
def change (F X : Op N) := Fᴴ * X * F - X

theorem local_change (hf : Supported S F) : Local S (change F) := by
  constructor
  · intro T ht X hx
    have h := enlarge ht hf
    exact subtract (multiply (multiply (adjoint h) hx) h) hx
  · intro T ht X Y hx
    rw [change,change,mul_sub,← Matrix.mul_assoc,commute (adjoint hf) hx ht]
    simp only [Matrix.mul_assoc]
  · intro T ht X Y hy
    rw [change,change,sub_mul]
    simp only [Matrix.mul_assoc,(commute hf hy ht).symm]

theorem local_test (ha : Supported S A) : Local S (fun X => A*X) := by
  constructor
  · intro T ht X hx
    exact multiply (enlarge ht ha) hx
  · intro T ht X Y hx
    rw [← Matrix.mul_assoc,commute ha hx ht,Matrix.mul_assoc]
  · intro T _ X Y _
    exact (Matrix.mul_assoc _ _ _).symm

end Qatlib.Papers.QImagTime19.MainResults.FilterSupport
