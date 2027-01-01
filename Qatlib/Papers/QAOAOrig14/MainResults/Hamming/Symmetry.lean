/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Basis

@[expose] public section

/-!
# Symmetric subspace of the QAOA circuit

Both component unitaries commute with coordinate permutations for
a weight-dependent cost. In particular the actual state is in the
weight subspace for every depth and choice of angles.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming

open Matrix
open Qatlib.Papers.AdiabVsAnn02.MainResults (hammingWeight cost13 bitToNat)
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Papers.QAOADepthCut22.MainResults.Definitions

variable {n p : ℕ} (σ : Equiv.Perm (Fin n))

/-- Action of a coordinate permutation on strings. -/
def permute := σ.arrowCongr (Equiv.refl Bool)

/-- Weight is invariant under relabeling the coordinates. -/
theorem weight_permute (x : Fin n → Bool) :
    hammingWeight (permute σ x) = hammingWeight x :=
  σ.symm.sum_comp (fun i => bitToNat (x i))

variable (c : ℕ → ℝ)

/-- The physical one-layer kernel is invariant under simultaneous
permutation of the input and output labels. -/
theorem step_permute (β γ : ℝ) (x y : Fin n → Bool) :
    step β γ (c ∘ hammingWeight) (permute σ x) (permute σ y) =
      step β γ (c ∘ hammingWeight) x y := by
  rw [step_entry,step_entry,Function.comp_apply,Function.comp_apply,weight_permute]
  congr 1
  exact σ.symm.prod_comp (fun i => q (-β) (x i) (y i))

/-- Every circuit depth shares the same invariance. -/
theorem circuit_permute (β γ : Fin p → ℝ) (x y : Fin n → Bool) :
    circuit p β γ (c ∘ hammingWeight) (permute σ x) (permute σ y) =
      circuit p β γ (c ∘ hammingWeight) x y := by
  induction p generalizing x y with
  | zero => simp [circuit,Matrix.one_apply]
  | succ p ih =>
    rw [circuit,Matrix.mul_apply,Matrix.mul_apply]
    exact (Fintype.sum_equiv (permute σ) _ _ fun z => by rw [ih,step_permute]).symm

/-- The full circuit preserves the symmetric subspace for any
real-valued function of the weight. -/
theorem invariant (β γ : Fin p → ℝ) {ψ : (Fin n → Bool) → ℂ} (hψ : ψ ∈ symmetric n) :
    circuit p β γ (c ∘ hammingWeight) *ᵥ ψ ∈ symmetric n := by
  rw [mem_symmetric] at hψ ⊢
  intro x y h
  obtain ⟨τ,hτ⟩ := perm_of_index h
  change permute τ x = y at hτ
  rw [← hτ,Matrix.mulVec,Matrix.mulVec,dotProduct,dotProduct]
  refine Fintype.sum_equiv (permute τ) _ _ fun z => ?_
  rw [circuit_permute,hψ (permute τ z) z (Fin.ext (weight_permute τ z))]

/-- The source example uses a symmetric state at every depth. -/
theorem state_symmetric (β γ : Fin p → ℝ) (n : ℕ) :
    state β γ (cost (n := n)) ∈ symmetric n := by
  exact invariant (cost13 3 n) β γ (mem_symmetric.mpr fun _ _ _ => rfl)

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming
