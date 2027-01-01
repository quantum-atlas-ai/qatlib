/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseLists.Equal

@[expose] public section

/-!
# Uniform label widths for different sparse matrices

Padding with zero coefficients leaves the exact operator and its row
mass unchanged. Only active labels carry the common coefficient.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SparseLists

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Concepts.BlockEncoding.EncodingCore

variable {D d m q : ℕ} {A : Operator D} {γ M : ℝ}

/-- A one-sparse unitary list with a single weight on its active terms. -/
def Encodes (A : Operator D) (γ : ℝ) (u : Terms D q) : Prop :=
  u.op = A ∧ (∀ i, Sparse 1 (u.gate i)) ∧ ∀ i, u.coeff i = 0 ∨ u.coeff i = γ

theorem identity_sparse : Sparse 1 (1 : Operator D) := by
  have h := matrix_sparse (Equiv.refl (Fin D)) (fun _ => 1)
  have he : matrix (Equiv.refl (Fin D)) (fun _ => 1) = (1 : Operator D) := by
    ext i j
    by_cases h : i = j <;> simp [matrix,Matrix.one_apply,h]
  exact he ▸ h

theorem padded {r : ℕ} (hr : r ≤ q) (hg : 0 ≤ γ)
    (U : Fin r → Operator D) (hu : ∀ i, U i ∈ Matrix.unitaryGroup _ ℂ ∧ Sparse 1 (U i))
    (he : ∑ i, (γ:ℂ) • U i = A) :
    ∃ u : Terms D q, Encodes A γ u ∧ coefficientMass u.coeff = r*γ := by
  let e : Fin q ≃ (Fin r ⊕ Fin (q-r)) := Fintype.equivOfCardEq (by simp; omega)
  let c : Fin r ⊕ Fin (q-r) → ℂ := Sum.elim (fun _ => (γ:ℂ)) (fun _ => 0)
  let V : Fin r ⊕ Fin (q-r) → Operator D := Sum.elim U (fun _ => 1)
  have hv (i) : V i ∈ Matrix.unitaryGroup _ ℂ ∧ Sparse 1 (V i) := by
    cases i with
    | inl j => exact hu j
    | inr j => exact ⟨one_mem _,identity_sparse⟩
  refine ⟨⟨fun i => c (e i),fun i => V (e i),fun i => (hv _).1⟩,
    ⟨?_,fun i => (hv _).2,?_⟩,?_⟩
  · change ∑ i, c (e i) • V (e i) = _
    rw [Equiv.sum_comp e (fun i => c i • V i),Fintype.sum_sum_type]
    simpa only [c,V,Sum.elim_inl,Sum.elim_inr,zero_smul,Finset.sum_const_zero,add_zero] using he
  · intro i
    change c (e i) = 0 ∨ c (e i) = γ
    cases e i <;> simp [c]
  · change ∑ i, ‖c (e i)‖ = _
    rw [Equiv.sum_comp e (fun i => ‖c i‖),Fintype.sum_sum_type]
    simp [c,hg]

/-- All terms have the same nonzero coefficient γ. Extra positions in
the common-width label are inactive identity gates. -/
theorem row (hs : Sparse d A) (hg : 0 < γ) (hm : 0 < M)
    (hb : ∀ i j, ‖A i j‖ ≤ M) (hq : count d γ M ≤ q) :
    ∃ u : Terms D q, Encodes A γ u ∧ coefficientMass u.coeff = count d γ M*γ := by
  obtain ⟨U,hu,he⟩ := equal_weight hs hg hm hb
  exact padded hq hg.le U hu he

/-- Unit vectors in the computational basis recover the entrywise bound. -/
theorem entry (A : Operator D) (i j : Fin D) : ‖A i j‖ ≤ ‖A‖ := by
  let e : EuclideanSpace ℂ (Fin D) := EuclideanSpace.single j 1
  have h := (PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin D) ℂ).symm (A *ᵥ e)) i).trans
    (Matrix.l2_opNorm_mulVec A e)
  simpa [e,PiLp.norm_single] using h

end Qatlib.Papers.LindbladSim16.MainResults.SparseLists
