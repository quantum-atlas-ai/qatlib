/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal.Components
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal.Frequency

@[expose] public section

/-!
# Fourier modes of the two amplitude pairs

The site pair diagonalizes the mixer update. The bond pair
diagonalizes the cost update. Both are computed directly from
the full physical register.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal

open Matrix

variable {n : ℕ} (k : Site n)

/-- Alternating Fourier transform of a family of amplitude vectors. -/
def mode (f : Site n → Ket n) : Ket n := ∑ j, weight k j • f j

/-- Entrywise evaluation of a mode. -/
theorem mode_apply (f : Site n → Ket n) (x : Site n → Bool) :
    mode k f x = ∑ j, weight k j * f j x := by
  simp only [mode,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

/-- Linearity takes any common matrix action and phase outside the sum. -/
theorem transport {f g : Site n → Ket n} {z : ℂ}
    {M : Matrix (Site n → Bool) (Site n → Bool) ℂ}
    (h : ∀ j, f j = z • (M *ᵥ g j)) : mode k f = z • (M *ᵥ mode k g) := by
  rw [mode,mode,Matrix.mulVec_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [h,Matrix.mulVec_smul,smul_comm]

/-- A normalized phase factor can be kept in front of either mode. -/
theorem transport_scaled {f g : Site n → Ket n} {z : ℂ}
    {M : Matrix (Site n → Bool) (Site n → Bool) ℂ} (a : ℂ)
    (h : ∀ j, f j = z • (M *ᵥ g j)) :
    a • mode k f = z • (M *ᵥ (a • mode k g)) := by
  rw [transport k h,Matrix.mulVec_smul,smul_comm]

variable (ψ : Ket n)

/-- Site component with mixer phase exp(−2iβ). -/
def siteP := mode k (fun j => left j ψ + right j ψ)

/-- Complementary site component with mixer phase exp(2iβ). -/
def siteQ := -Complex.I • mode k (fun j => left j ψ - right j ψ)

/-- Bond component with cost phase exp(iγ). Its vanishing
restricts the support of the final state. -/
def bondP := wave (theta k) • mode k (fun j => loss j ψ)

/-- Complementary bond component with cost phase exp(−iγ). -/
def bondQ := (-Complex.I * wave (theta k)) • mode k (fun j => gain j ψ)

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal
