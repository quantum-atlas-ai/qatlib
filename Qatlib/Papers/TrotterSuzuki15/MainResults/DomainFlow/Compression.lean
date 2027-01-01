/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Factorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transfer of finite polynomial identities on a common invariant domain
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- Algebraic operators on the common invariant domain. Continuity in
the ambient norm is not part of this definition. -/
abbrev Operator (D : Type) [NormedAddCommGroup D] [NormedSpace ℂ D] :=
  Module.End ℂ D

/-- Two finite coordinate maps. They will only need to preserve a
specified finite set of intermediate vectors in an algebraic identity. -/
structure Chart (D : Type) [NormedAddCommGroup D] [NormedSpace ℂ D] where
  /-- Number of coordinates. -/
  size : ℕ
  /-- Passage to finite coordinates. -/
  encode : D →ₗ[ℂ] (Fin size → ℂ)
  /-- Return to the original domain. -/
  decode : (Fin size → ℂ) →ₗ[ℂ] D

/-- Every finite set is contained in a finite-dimensional subspace.
An algebraic complement gives a linear coordinate map on the whole domain. -/
theorem chart_exists {s : Set D} (hs : s.Finite) :
    ∃ C : Chart D, ∀ x ∈ s, C.decode (C.encode x) = x := by
  let V := Submodule.span ℂ s
  let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ hs
  let e := (Module.finBasis ℂ V).equivFun
  obtain ⟨W,hW⟩ := V.exists_isCompl
  let P := V.projectionOnto W hW
  refine ⟨⟨_,e.toLinearMap.comp P,V.subtype.comp e.symm.toLinearMap⟩,?_⟩
  intro x hx
  let u : V := ⟨x,Submodule.subset_span hx⟩
  change (e.symm (e (P u)) : V).val = x
  rw [LinearEquiv.symm_apply_apply]
  exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hW u)

/-- Square matrices associated with the finite coordinates. -/
abbrev Chart.Mat (C : Chart D) := Matrix (Fin C.size) (Fin C.size) ℂ

/-- Compress each individual generator by the same two maps. -/
def Chart.matrix (C : Chart D) (A : Operator D) : C.Mat :=
  LinearMap.toMatrix' (C.encode.comp (A.comp C.decode))

/-- A matrix expression reproduces an algebraic operator at each
specified input, whenever the chart fixes a suitable finite set. -/
def Copies (A : Operator D) (F : (C : Chart D) → C.Mat) : Prop :=
  ∀ v : D, ∃ s : Set D, s.Finite ∧
    ∀ C : Chart D, (∀ x ∈ s, C.decode (C.encode x) = x) →
      (F C) *ᵥ (C.encode v) = C.encode (A v)

/-- Compressing a single letter only requires preservation of its input. -/
theorem copies_letter (A : Operator D) : Copies A (fun C => C.matrix A) := by
  intro v
  refine ⟨{v},Set.finite_singleton v,?_⟩
  intro C hC
  simp only [Chart.matrix,LinearMap.toMatrix'_mulVec,LinearMap.comp_apply,
    hC v (Set.mem_singleton v)]

/-- Identical matrix expressions on every finite chart give identical
operators on the common domain, even in infinite dimension. -/
theorem Copies.unique {A B : Operator D} {F G : (C : Chart D) → C.Mat}
    (ha : Copies A F) (hb : Copies B G) (he : ∀ C, F C = G C) : A = B := by
  ext v
  obtain ⟨s,hs,h⟩ := ha v
  obtain ⟨t,ht,g⟩ := hb v
  obtain ⟨C,hC⟩ := chart_exists ((hs.union ht).insert (A v) |>.insert (B v))
  have ea := h C fun x hx => hC x (by simp [hx])
  have eb := g C fun x hx => hC x (by simp [hx])
  have ec : C.encode (A v) = C.encode (B v) := by rw [← ea,← eb,he]
  exact (hC (A v) (by simp)).symm.trans ((congrArg C.decode ec).trans (hC (B v) (by simp)))

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
