/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.Setup

@[expose] public section

/-!
# Normalized physical factors of the initial product state

The initial product hypothesis of arXiv:1901.07653v3, Equation (23),
allows scalar factors in an arbitrary convention. Normalizing each
site has no residual scalar on a unit vector.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter

/-- An exact tensor of one vector on each physical site. -/
def tensor {I : Type} [Fintype I] [DecidableEq I] (u : I → State Bool) : State (I → Bool) :=
  (EuclideanSpace.equiv (I → Bool) ℂ).symm fun x => ∏ i, amp (u i) (x i)

/-- The amplitude at a full configuration. -/
theorem tensor_amp {I : Type} [Fintype I] [DecidableEq I] (u : I → State Bool) (x : I → Bool) :
    amp (tensor u) x = ∏ i, amp (u i) (x i) := rfl

/-- The tensor norm is the product of the factor norms. -/
theorem tensor_norm {I : Type} [Fintype I] [DecidableEq I] (u : I → State Bool) :
    ‖tensor u‖ = ∏ i, ‖u i‖ := by
  classical
  apply (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ x : I → Bool, ‖∏ i, amp (u i) (x i)‖ ^ 2) = _
  simp only [norm_prod,← Finset.prod_pow]
  simp_rw [EuclideanSpace.norm_sq_eq]
  rw [Fintype.prod_sum (κ := fun _ : I => Bool)]
  rfl

variable {N : ℕ} {ψ₀ : State (Bits N)}

/-- A normalized input as in Equation (23) is a tensor of normalized
single-qubit states, with its original global phase retained. -/
theorem normalized (hψ : ‖ψ₀‖ = 1) (hp : ProductClustering.Product ψ₀) :
    ∃ u : Fin N → State Bool, (∀ i, ‖u i‖ = 1) ∧
      ∀ x, amp ψ₀ x = ∏ i, amp (u i) (x i) := by
  obtain ⟨a,ha⟩ := hp
  let v := fun i => (EuclideanSpace.equiv Bool ℂ).symm (a i)
  have hv : ψ₀ = tensor v := by
    ext x
    exact ha x
  have hs : ∏ i, ‖v i‖ = 1 := (tensor_norm v).symm.trans (hv ▸ hψ)
  have hn (i : Fin N) : ‖v i‖ ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (hs.trans_ne one_ne_zero) i (Finset.mem_univ _)
  refine ⟨fun i => ((‖v i‖ : ℝ) : ℂ)⁻¹ • v i,?_,?_⟩
  · intro i
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,inv_mul_cancel₀ (hn i)]
  · intro x
    have he (i : Fin N) : amp (((‖v i‖ : ℝ) : ℂ)⁻¹ • v i) (x i) =
        ((‖v i‖ : ℝ) : ℂ)⁻¹ * amp (v i) (x i) := rfl
    rw [hv,tensor_amp]
    simp only [he,Finset.prod_mul_distrib,Finset.prod_inv_distrib,← Complex.ofReal_prod,hs,
      Complex.ofReal_one,inv_one,one_mul]

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport
