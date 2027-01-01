/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Spin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Orthogonality and completeness of all spin products

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}


namespace ProductState

/-- Label the tensor products by the subset of excited spins. -/
def wave (s : ℝ) (b x : Bits n) := ∏ i, spin s (b i) (x i)

/-- A product of local Kronecker deltas is the delta on words. -/
theorem site_delta (x y : Bits n) (a : ℝ) :
    (∏ i, if x i = y i then a else 0) = if x = y then a^n else 0 := by
  split
  · rename_i h
    simp [h]
  rename_i h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- The tensor columns resolve each computational basis state. -/
theorem wave_columns (s : ℝ) (x y : Bits n) :
    ∑ b, wave s b x*wave s b y = if x = y then scale s ^ n else 0 := by
  simp only [wave,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun i b => spin s b (x i)*spin s b (y i))]
  simp_rw [spin_columns]
  exact site_delta x y _

/-- The product rows are mutually orthogonal, also at degenerate energies. -/
theorem wave_rows (s : ℝ) (x y : Bits n) :
    wave s x ⬝ᵥ wave s y = if x = y then scale s ^ n else 0 := by
  simp only [dotProduct,wave,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun i b => spin s (x i) b*spin s (y i) b)]
  simp_rw [spin_rows]
  exact site_delta x y _

/-- Every product state has strictly positive squared mass. -/
theorem wave_pos (hs : 0 ≤ s) (x : Bits n) : 0 < wave s x ⬝ᵥ wave s x := by
  rw [wave_rows,ite_eq_left rfl]
  exact pow_pos (scale_pos hs) _

/-- A vector orthogonal to every product state vanishes in every coordinate. -/
theorem complete (hs : 0 ≤ s) (hv : ∀ b, wave s b ⬝ᵥ v = 0) : v = 0 := by
  funext x
  have h : (∑ b, wave s b x * (wave s b ⬝ᵥ v)) = 0 := by simp [hv]
  simp only [dotProduct,Finset.mul_sum,← mul_assoc] at h
  rw [Finset.sum_comm] at h
  simp_rw [← Finset.sum_mul,wave_columns] at h
  have he : scale s ^ n * v x = 0 := by simpa using h
  exact (mul_eq_zero.mp he).resolve_left (pow_pos (scale_pos hs) _).ne'

end ProductState

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
