/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.AmplitudeSearch.RobustVerify.PhaseHybrid
public import Qatlib.Foundations.Information.States.PureStateMath.Tensor
public import Qatlib.Foundations.Information.States.PureStateMath.PolymorphicPartialTrace

@[expose] public section

/-!
# Coherent verification on fresh registers

A verifier in [HoyerMoscaDeWolf2003, Sections 2–3] may leave arbitrary
workspace. We retain the full record and act on a fresh copy for each
test. Every control address is a function of the existing basis state.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath PolymorphicPartialTrace
open Qatlib.Concepts.AmplitudeSearch.RobustVerify

/-- A square matrix on a finite computational basis. -/
abbrev Gate (W : Type) := Matrix W W ℂ

variable {W R : Type} [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]

omit [Fintype W] [Fintype R] in
/-- Coherent selection of identities is the identity on the joint register. -/
theorem select_one : controlledBlock (fun _ : R => (1 : Gate W)) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases h : i = j <;> simp [controlledBlock, Matrix.one_apply, h]

omit [DecidableEq W] in
/-- Multiplexing each factor in a product composes the corresponding blocks in order. -/
theorem select_mul (A B : R → Gate W) :
    controlledBlock (fun r => A r * B r) = controlledBlock A * controlledBlock B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [controlledBlock, ite_mul, zero_mul, Finset.sum_ite_irrel]
  by_cases h : i = j <;> simp [h, Matrix.mul_apply]

omit [Fintype W] [DecidableEq W] [Fintype R] in
/-- Taking the adjoint of the controlled verifier reverses each branch. -/
theorem select_adjoint (A : R → Gate W) :
    (controlledBlock A)ᴴ = controlledBlock (fun r => (A r)ᴴ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases h : i = j
  · subst j
    simp [controlledBlock]
  simp [controlledBlock, h, Ne.symm h]

/-- Controlled execution of arbitrary unitary verifier blocks is unitary. -/
theorem select_unitary (A : R → Gate W) (h : ∀ r, A r ∈ unitaryGroup W ℂ) :
    controlledBlock A ∈ unitaryGroup (R × W) ℂ := by
  rw [mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, select_adjoint, ← select_mul]
  have hh (r : R) : A r * (A r)ᴴ = 1 := mem_unitaryGroup_iff.mp (h r)
  simp_rw [hh]
  exact select_one

omit [DecidableEq W] in
/-- A verifier controlled by the existing record acts blockwise on all
columns, including entangled inputs. -/
theorem select_entry (A : R → Gate W) (B : Gate (R × W)) (r : R) (w : W) (y : R × W) :
    (controlledBlock A * B) (r, w) y = ∑ b, A r w b * B (r, b) y := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [controlledBlock, ite_mul, Finset.sum_ite_irrel]

/-- Appending the fresh verifier register multiplies each old amplitude
by the corresponding entry in the selected verifier's initial column. -/
theorem fresh_entry (A : R → Gate W) (B : Gate R) (r r₀ : R) (w w₀ : W) :
    (controlledBlock A * TensorGate B (1 : Gate W)) (r, w) (r₀, w₀) = B r r₀ * A r w w₀ := by
  rw [select_entry]
  simp [tensorGate_apply, Matrix.one_apply, mul_ite, mul_comm]

/-- A unitary circuit started at one basis state has total Born mass one. -/
theorem column_normalized {U : Gate W} (hu : U ∈ unitaryGroup W ℂ) (w : W) :
    Normalized (fun y => U y w) := by
  have ht := normalized_applyGate hu (normalized_ket w)
  have he : ApplyGate U (Ket w) = fun y => U y w := funext fun y => applyGate_eq_mulVec_ket U w y
  rwa [he] at ht

end Qatlib.Papers.BndErrSearch03.MainResults.Search
