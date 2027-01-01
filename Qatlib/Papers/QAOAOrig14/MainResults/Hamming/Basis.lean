/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Sector

@[expose] public section

/-!
# Normalized weight states

The coordinate basis of the smaller register lifts to an orthonormal
basis of the symmetric subspace in the full register.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming

open Matrix

variable {n : ℕ}

/-- The weight basis of the symmetric subspace. -/
def basis (n : ℕ) : Module.Basis (Fin (n+1)) ℂ (symmetric n) :=
  (Pi.basisFun ℂ _).map (LinearEquiv.ofInjective (expand n) (expand_injective n))

/-- The basis ket in the full n-bit register. -/
def ket (w : Fin (n+1)) : (Fin n → Bool) → ℂ := (basis n w).val

/-- The ket is constant on its own sector and zero elsewhere. -/
theorem ket_apply (w : Fin (n+1)) (x : Fin n → Bool) :
    ket w x = if index x = w then (factor w : ℂ)⁻¹ else 0 := by
  change (Pi.basisFun ℂ _ w) (index x) / (factor (index x) : ℂ) = _
  by_cases h : index x = w
  · simp [Pi.basisFun_apply,h]
  · simp [Pi.basisFun_apply,h]

private theorem ket_norm (w : Fin (n+1)) : star (ket w) ⬝ᵥ ket w = 1 := by
  have hf : (factor w : ℂ)^2 = ((sector w).card : ℂ) := by
    rw [← Complex.ofReal_pow,factor,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  calc
    _ = ∑ x : Fin n → Bool, if index x = w then ((factor w : ℂ)^2)⁻¹ else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : index x = w <;> simp [ket_apply,h,sq]
    _ = ((sector w).card : ℂ) * ((factor w : ℂ)^2)⁻¹ := by
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      rfl
    _ = 1 := by rw [← hf,mul_inv_cancel₀ (pow_ne_zero _ (factor_ne _))]

/-- The n+1 kets form an orthonormal basis in the physical inner product. -/
theorem ket_inner (w v : Fin (n+1)) :
    star (ket w) ⬝ᵥ ket v = if w = v then 1 else 0 := by
  by_cases h : w = v
  · rw [h,ite_eq_left rfl,ket_norm]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : index x = w <;> simp [ket_apply,hx,h]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming
