/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Packing.Encode

@[expose] public section

/-!
# A single multiplication recovers all autocorrelation coefficients
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Packing

open Finset
open Qatlib.Papers.OrderedInsert99.MainResults.Circle

variable {n j B : ℕ}

/-- The displacement read from a product digit, measured from the middle. -/
def lag (n k : ℕ) : ℕ := (n-1-k) + (k-(n-1))

/-- Multiplication of the reversed coefficient array by the original array
collects equal displacements into the same power of the base. -/
theorem multiply (B n : ℕ) (v : ℕ → ℤ) :
    encode B (fun i => v (n-1-i)) n * encode B v n =
      encode B (fun k => corr n v (lag n k)) (2*n) := by
  rw [value,value,value,sum_mul_sum]
  simp_rw [corr,sum_accum,Finset.sum_mul]
  rw [← sum_product',sum_sigma']
  refine sum_bij'
    (fun p _ => ⟨p.1+p.2,min (n-1-p.1) p.2⟩)
    (fun p _ => (n-1-(p.2+(n-1-p.1)),p.2+(p.1-(n-1)))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ h
    simp only [mem_product,mem_sigma,mem_range,lag] at h ⊢
    omega
  · rintro ⟨i,j⟩ h
    simp only [mem_product,mem_sigma,mem_range,lag] at h ⊢
    omega
  · rintro ⟨i,j⟩ h
    simp only [mem_product,mem_range,Prod.mk.injEq] at h ⊢
    omega
  · rintro ⟨i,j⟩ h
    simp only [mem_sigma,mem_range,lag] at h
    have h₁ : n-1-(j+(n-1-i)) + (j+(i-(n-1))) = i := by omega
    have h₂ : min (n-1-(n-1-(j+(n-1-i)))) (j+(i-(n-1))) = j := by omega
    exact congrArg₂ (fun a b : ℕ => (⟨a,b⟩ : Σ _ : ℕ, ℕ)) h₁ h₂
  · rintro ⟨i,j⟩ h
    simp only [mem_product,mem_range] at h
    dsimp only
    rw [pow_add]
    rcases le_total (n-1-i) j with he|he
    · rw [min_eq_left he,show n-1-i+lag n (i+j) = j by unfold lag;omega]
      ring
    · rw [min_eq_right he,show j+lag n (i+j) = n-1-i by unfold lag;omega]
      ring

end Qatlib.Papers.OrderedSearch06.MainResults.Packing
