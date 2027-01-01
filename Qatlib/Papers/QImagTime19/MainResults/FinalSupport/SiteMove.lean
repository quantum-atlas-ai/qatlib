/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.CutProduct
public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.Mirror

@[expose] public section

/-!
# Prepare a replacement factor using only the designated physical sites

A normalized factor may be replaced exactly when the product outside
the chosen sites stays fixed. We also combine two consecutive local
gates into one gate on the union of their physical supports.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport.SiteMove

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.FinalSupport.CutProduct

variable {N : ℕ} {S T : Finset (Fin N)} {u a : Fin N → State Bool}
    {χ : State (Bits N)} {U V : Matrix (Bits N) (Bits N) ℂ}

/-- Any prescribed normalized replacement on S is possible, preserving
all exterior factors. The local matrix exists without new qubits. -/
theorem insert (hu : ∀ i, ‖u i‖ = 1) (hχ : ‖χ‖ = 1)
    {b : (S → Bool) → ℂ}
    (hf : amplitude (splitSites S) χ = vecMulVec (part u (fun i => i ∉ S)) b) :
    ∃ U, LocalUnitary (splitSites S) U ∧ act U (tensor u) = χ := by
  have ht : ‖tensor u‖ = 1 := by simp [tensor_norm,hu]
  have hp := CutProduct.normalized hu (fun i => i ∉ S)
  have hs := CutProduct.first (splitSites S) hχ hp hf
  have hs' := CutProduct.first (splitSites S) ht hp (CutProduct.split S (tensor_amp u))
  obtain ⟨W,hW,hw⟩ := Mirror.match_state (splitSites S) hχ ht (hs.trans hs'.symm)
  exact ⟨_,⟨W,hW,rfl⟩,hw⟩

/-- A simultaneous change of the single-site states on S. -/
theorem replace (hu : ∀ i, ‖u i‖ = 1) (ha : ∀ i, ‖a i‖ = 1)
    (ho : ∀ i, i ∉ S → a i = u i) :
    ∃ U, LocalUnitary (splitSites S) U ∧ act U (tensor u) = tensor a := by
  have h : part a (fun i => i ∉ S) = part u (fun i => i ∉ S) := by
    funext x
    exact Finset.prod_congr rfl fun i _ => by rw [ho _ i.property]
  have hs := CutProduct.split S (tensor_amp a)
  rw [h] at hs
  exact insert hu (by simp [tensor_norm,ha]) hs

/-- Joint preparation on the exceptional block after all remaining
sites have been set to their desired one-qubit states. -/
theorem finish (ha : ∀ i, ‖a i‖ = 1) (hχ : ‖χ‖ = 1)
    {b : (S → Bool) → ℂ}
    (hf : ∀ x, amp χ x = b (fun i : S => x i) * ∏ i ∈ Sᶜ, amp (a i) (x i)) :
    ∃ U, LocalUnitary (splitSites S) U ∧ act U (tensor a) = χ :=
  insert ha hχ (CutProduct.joined S hf)

/-- A local unitary is unitary on the full register. -/
theorem global (h : LocalUnitary (splitSites S) U) :
    U ∈ Matrix.unitaryGroup (Bits N) ℂ := by
  obtain ⟨_,hu,rfl⟩ := h
  exact lift_unitary _ hu

/-- Conversely, when a supported operator is globally unitary,
its local matrix is unitary on the very same support. -/
theorem restrict (hs : Supported S U) (hu : U ∈ Matrix.unitaryGroup (Bits N) ℂ) :
    LocalUnitary (splitSites S) U := by
  obtain ⟨A,rfl⟩ := hs
  refine ⟨A,?_,rfl⟩
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,lift_adjoint,lift_mul] at hu
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]
  ext x y
  let z := fun _ : {i // i ∉ S} => false
  have he := congrArg (fun M : Matrix (Bits N) (Bits N) ℂ =>
    M ((splitSites S).symm (z,x)) ((splitSites S).symm (z,y))) hu
  simpa [lift,Matrix.one_apply] using he

/-- Bundle two successive operations into a single operation on the
union. Their supports may overlap. -/
theorem merge (hU : LocalUnitary (splitSites S) U) (hV : LocalUnitary (splitSites T) V) :
    LocalUnitary (splitSites (S ∪ T)) (V * U) := by
  have hu : Supported S U := by obtain ⟨W,_,hw⟩ := hU; exact ⟨W,hw⟩
  have hv : Supported T V := by obtain ⟨W,_,hw⟩ := hV; exact ⟨W,hw⟩
  apply restrict _ (Submonoid.mul_mem _ (global hV) (global hU))
  obtain ⟨A,hA⟩ := enlarge (Finset.subset_union_left (s₂ := T)) hu
  obtain ⟨B,hB⟩ := enlarge (Finset.subset_union_right (s₁ := S)) hv
  exact ⟨B * A,by rw [hA,hB,lift_mul]⟩

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport.SiteMove
