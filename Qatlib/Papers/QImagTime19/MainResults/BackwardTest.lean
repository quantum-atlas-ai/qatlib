/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalAccuracy

@[expose] public section

/-!
# Backward propagation of a local observable

An approximating gate outside the readout region leaves the test
unchanged. When their supports intersect, the test can spread over
the gate support. These facts apply even when the register on which
the subsequent gates run is entangled. The error analysis uses them
in reverse chronological order.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.BackwardTest

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open Qatlib.Papers.QImagTime19.MainResults.LatticeSupport
open Qatlib.Papers.QImagTime19.MainResults.CorrelationStep

variable {N : ℕ} {S T : Finset (Fin N)}
  {A U : Matrix (Bits N) (Bits N) ℂ}

/-- Translate a physical support in the complement into an operator
on the environment of the specified split. -/
theorem as_exterior (hd : Disjoint S T) (ha : Supported S A) :
    ∃ B, A = FilterIdentity.exterior (splitSites T) B := by
  have hs : S ⊆ Tᶜ := fun i hi =>
    Finset.mem_compl.mpr (Finset.disjoint_left.mp hd hi)
  obtain ⟨B,rfl⟩ := enlarge hs ha
  let restrict (x : {i // i ∉ T} → Bool) (i : (Tᶜ : Finset (Fin N))) :=
    x ⟨i.val, Finset.mem_compl.mp i.property⟩
  refine ⟨B.submatrix restrict restrict, ?_⟩
  ext x y
  let f (z : Bits N) (i : {i // i ∉ Tᶜ}) := z i.val
  let g (z : Bits N) (i : T) := z i.val
  have he : f x = f y ↔ g x = g y := by
    constructor
    · exact fun h => funext fun i => congrFun h ⟨i.val,by simp [i.property]⟩
    · exact fun h => funext fun i => congrFun h ⟨i.val,by simpa using i.property⟩
  rw [splitSites_apply]
  change (if f x = f y then _ else _) = _
  simp only [he]
  rfl

/-- A support containing the operator pulled back through one gate. -/
def prior (T S : Finset (Fin N)) : Finset (Fin N) :=
  if Disjoint S T then S else S ∪ T

theorem subset_prior (T S : Finset (Fin N)) : S ⊆ prior T S := by
  unfold prior
  split
  · exact Finset.Subset.refl _
  · exact Finset.subset_union_left

/-- A remote gate has no effect on the test, even on entangled inputs. -/
theorem unchanged (hd : Disjoint S T) (ha : Supported S A)
    (hu : LocalUnitary (splitSites T) U) : Uᴴ * A * U = A := by
  obtain ⟨B,rfl⟩ := as_exterior hd ha
  obtain ⟨V,hV,rfl⟩ := hu
  have h := Unitary.star_mul_self_of_mem (lift_unitary (splitSites T) hV)
  rw [Matrix.star_eq_conjTranspose] at h
  rw [Matrix.mul_assoc, (FilterIdentity.disjoint _ _ _).eq, ← Matrix.mul_assoc, h, one_mul]

/-- A gate meeting the region enlarges its support at most by its own wires. -/
theorem supported (ha : Supported S A) (hu : LocalUnitary (splitSites T) U) :
    Supported (prior T S) (Uᴴ * A * U) := by
  unfold prior
  split
  next h => rwa [unchanged h ha hu]
  next =>
    have hU : Supported T U := by obtain ⟨V,_,hv⟩ := hu; exact ⟨V,hv⟩
    obtain ⟨B,rfl⟩ := enlarge (Finset.subset_union_left (s₂ := T)) ha
    obtain ⟨V,rfl⟩ := enlarge (Finset.subset_union_right (s₁ := S)) hU
    exact ⟨Vᴴ * B * V,by rw [lift_adjoint, lift_mul, lift_mul]⟩

/-- Moving the gate from the states to the observable preserves the expectation. -/
theorem pull (A U : Matrix (Bits N) (Bits N) ℂ) (ψ : State (Bits N)) :
    inner ℂ (act U ψ) (act A (act U ψ)) = inner ℂ ψ (act (Uᴴ * A * U) ψ) := by
  rw [FilterIdentity.move, act_mul, act_mul]

/-- The operator remains a Hermitian contraction when pulled back. -/
theorem contraction (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1)
    (hu : U ∈ Matrix.unitaryGroup (Bits N) ℂ) :
    (Uᴴ * A * U).IsHermitian ∧ ‖Uᴴ * A * U‖ ≤ 1 := by
  refine ⟨Matrix.isHermitian_conjTranspose_mul_mul _ ha, (norm_mul_le _ _).trans ?_⟩
  rw [CStarRing.norm_of_mem_unitary hu, mul_one]
  refine (norm_mul_le _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose, CStarRing.norm_of_mem_unitary hu, one_mul]
  exact hn

end Qatlib.Papers.QImagTime19.MainResults.BackwardTest
