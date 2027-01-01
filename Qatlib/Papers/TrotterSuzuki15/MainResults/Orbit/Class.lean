/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Span
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The algebra of observables bounded on a single orbit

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

/-- Membership in some finite family of observables, allowing a final
linear combination. Only the commutator with the total X is used. -/
def ControlledBy (X Y : Operator D) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (F : ι → Operator D),
    (∀ i, Testable (F i)) ∧ (∀ i, ad X (F i) ∈ hull F) ∧ Y ∈ hull F

/-- Identity has zero commutator. -/
theorem identity (X : Operator D) : ControlledBy X 1 := by
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ => testable_one,?_,hull_mem _ ()⟩
  intro _
  change X * 1 - 1 * X ∈ _
  rw [mul_one,one_mul,sub_self]
  exact Submodule.zero_mem _

/-- Closure under multiplication uses a finite product index set. -/
theorem ControlledBy.mul (ha : ControlledBy X A) (hb : ControlledBy X B) :
    ControlledBy X (A * B) := by
  obtain ⟨I,fI,F,hF,hf,ha⟩ := ha
  obtain ⟨J,fJ,H,hH,hh,hb⟩ := hb
  exact ⟨I × J,inferInstance,fun ij => F ij.1 * H ij.2,
    fun ij => (hF ij.1).mul (hH ij.2),closed_product hf hh,span_product ha hb⟩

/-- Closure under addition uses a disjoint union of test families. -/
theorem ControlledBy.add (ha : ControlledBy X A) (hb : ControlledBy X B) :
    ControlledBy X (A + B) := by
  obtain ⟨I,fI,F,hF,hf,ha⟩ := ha
  obtain ⟨J,fJ,H,hH,hh,hb⟩ := hb
  let G := Sum.elim F H
  have h₁ : hull F ≤ hull G := includes fun i => hull_mem G (Sum.inl i)
  have h₂ : hull H ≤ hull G := includes fun j => hull_mem G (Sum.inr j)
  refine ⟨I ⊕ J,inferInstance,G,?_,?_,Submodule.add_mem _ (h₁ ha) (h₂ hb)⟩
  · rintro (i|j)
    · exact hF i
    · exact hH j
  · rintro (i|j)
    · exact h₁ (hf i)
    · exact h₂ (hh j)

/-- Real scaling preserves the same finite family. -/
theorem ControlledBy.scale (ha : ControlledBy X A) (a : ℝ) :
    ControlledBy X (a • A) := by
  obtain ⟨I,fI,F,hF,hf,ha⟩ := ha
  exact ⟨I,fI,F,hF,hf,Submodule.smul_mem _ _ ha⟩

/-- Every controlled domain observable has bounded norm along the
given compact trajectory, with a constant allowed to depend on the input. -/
theorem ControlledBy.bound (h : ControlledBy X Y) (hU : Generated X U)
    (hz : Along U v z (Icc a b)) (hab : a ≤ b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ‖Y (z t)‖ ≤ M := by
  obtain ⟨I,fI,F,hF,hf,hY⟩ := h
  obtain ⟨K,hk,he⟩ := span_bound hY
  obtain ⟨B,hb,hq⟩ := bounded hU hz hab hF hf
  exact ⟨K*B, mul_nonneg hk hb, fun t ht => (he (z t)).trans
    (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hb).mpr (hq t ht)) hk)⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit
