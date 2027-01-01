/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Approximation
public import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# An integer gap for the simultaneous samples

The aggregate constant coefficient must be nonzero in this step. The
frequency shift used below enforces this condition whenever the original
coefficient vector is not identically zero.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Hermite

open scoped Nat

variable {ι : Type} [Fintype ι]

/-- Total coefficient of the constant frequency, with multiplicities. -/
def constant (j : ι → ℕ) (a : ι → ℤ) := ∑ i, if j i = 0 then a i else 0

/-- Cancelling the nonconstant frequencies does not increase the mass. -/
theorem constant_le (j : ι → ℕ) (a : ι → ℤ) : (constant j a).natAbs ≤ mass a := by
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs, constant, mass, Nat.cast_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  split <;> simp

/-- All nonconstant samples contribute multiples of p factorial. -/
theorem combine_residue {M N p : ℕ} {θ : ℝ} (hm : (M : ℝ) * θ ^ 2 = 1)
    (hp : 0 < p) (j : ι → ℕ) (a : ι → ℤ) (hj : ∀ i, j i ≤ N) :
    let f := kernel M N
    let d := size f p
    ∃ z : ℤ, combine M N p j a = ((p-1)! : ℤ) *
      (constant j a * (M : ℤ)^d * (f.eval 0)^p + (p : ℤ) * z) := by
  choose b hb using fun i => residue hm hp (hj i)
  refine ⟨∑ i, a i * b i, ?_⟩
  simp only [combine, constant, numerator, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hb i, ← Nat.mul_factorial_pred hp.ne', Nat.cast_mul]
  split <;> ring

private theorem not_dvd {p : ℕ} {a : ℤ} (h : a ≠ 0) (ha : a.natAbs < p) :
    ¬ (p : ℤ) ∣ a := by
  intro hd
  have e : p ∣ a.natAbs := Int.natCast_dvd.mp hd
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr h) e).not_gt ha

private theorem residue_ne {p M d : ℕ} {a b : ℤ} (hp : p.Prime)
    (hm : 0 < M) (hmp : M < p) (hb : 0 < b) (hbp : b.natAbs < p)
    (ha : a ≠ 0) (hap : a.natAbs < p) (z : ℤ) :
    a * (M : ℤ)^d * b^p + (p : ℤ) * z ≠ 0 := by
  intro e
  have h : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hx : (p : ℤ) ∣ a * (M : ℤ)^d * b^p := by
    rw [eq_neg_of_add_eq_zero_left e]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  rcases h.dvd_or_dvd hx with hx|hx
  · rcases h.dvd_or_dvd hx with he|he
    · exact not_dvd ha hap he
    exact hmp.not_ge (Nat.le_of_dvd hm (Int.natCast_dvd_natCast.mp (h.dvd_of_dvd_pow he)))
  exact not_dvd hb.ne' hbp (h.dvd_of_dvd_pow hx)

/-- A prime larger than the fixed denominator, the kernel constant and
the input mass ensures a gap of at least (p−1) factorial. -/
theorem gap {M N p : ℕ} {θ : ℝ} (hm : (M : ℝ) * θ ^ 2 = 1)
    (hp : p.Prime) (h₀ : 0 < M) (h₁ : M < p) (h₂ : ((kernel M N).eval 0).natAbs < p)
    (j : ι → ℕ) (a : ι → ℤ) (hj : ∀ i, j i ≤ N)
    (ha : constant j a ≠ 0) (hs : mass a < p) :
    (((p-1)! : ℕ) : ℝ) ≤ |(combine M N p j a : ℝ)| := by
  obtain ⟨z,hz⟩ := combine_residue hm hp.pos j a hj
  have hn := residue_ne (d := size (kernel M N) p) hp h₀ h₁ (kernel_zero M N) h₂
    ha ((constant_le j a).trans_lt hs) z
  rw [← Int.cast_abs, hz, abs_mul, Int.cast_mul, abs_of_nonneg (Int.natCast_nonneg _),
    Int.cast_natCast]
  apply le_mul_of_one_le_right (by positivity)
  exact_mod_cast (Int.add_one_le_of_lt (abs_pos.mpr hn))

end Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Hermite
