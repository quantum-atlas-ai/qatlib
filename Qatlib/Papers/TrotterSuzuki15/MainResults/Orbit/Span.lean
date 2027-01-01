/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite families of raw ordered products

We study the fixed-state version of the product estimate (5) in [TrotterSuzuki15].
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory DomainFlow
open UniformSpace Filter Set
open scoped Topology InnerProductSpace

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {J : Type} [Fintype J] {H : J → Operator D} {U : ℝ → Gate (Completion D)}
variable {A B X Y : Operator D} {v w : D} {z : ℝ → D} {t x y a b C M h : ℝ}
local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {I : Type} [Fintype I] {F : I → Operator D}

omit [Fintype I] [Fintype J] in
/-- Inclusion of the generators implies inclusion of the represented spans. -/
theorem includes (h : ∀ i, F i ∈ hull H) : hull F ≤ hull H := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact h i

omit [Fintype I] [Fintype J] in
/-- A product of spans lies in the span of all ordered products. -/
theorem span_product (ha : A ∈ hull F) (hb : B ∈ hull H) :
    A * B ∈ hull (fun ij : I × J => F ij.1 * H ij.2) := by
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨i,rfl⟩ := h
    apply includes _ (hull_left (F i) hb)
    intro j
    exact hull_mem _ (i,j)
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
  | smul c a _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h

omit [Fintype I] [Fintype J] in
/-- The Leibniz rule closes every ordered pair family without
imposing any new operator-domain invariance. -/
theorem closed_product (hf : ∀ i, ad X (F i) ∈ hull F) (hh : ∀ j, ad X (H j) ∈ hull H)
    (ij : I × J) : ad X (F ij.1 * H ij.2) ∈
      hull (fun ij : I × J => F ij.1 * H ij.2) := by
  have e : ad X (F ij.1 * H ij.2) =
      ad X (F ij.1) * H ij.2 + F ij.1 * ad X (H ij.2) := by
    simp only [ad, LinearMap.coe_mk, AddHom.coe_mk, sub_mul, mul_sub, mul_assoc]
    abel
  rw [e]
  exact Submodule.add_mem _ (span_product (hf ij.1) (hull_mem H ij.2))
    (span_product (hull_mem F ij.1) (hh ij.2))

end Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit
