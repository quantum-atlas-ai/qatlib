/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real and imaginary Hadamard readouts

[StroeksEtAl2024FreeFermion], Lemma 12 and Appendix G
([arXiv:2409.04550v4](https://arxiv.org/html/2409.04550v4#A7)).
The two normalized branch states are the reference basis ket and the image
of the other basis ket under the unitary. Their zero-control branches after
the final Hadamard give squared norms with phases one and imaginary unit.
The deterministic estimate combines the frequency error and the encoding
error of the matrix entry.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Qatlib.Papers.FreeFermion24.MainResults

/-- The squared length of the zero-control branch after interference. -/
noncomputable def hadamardZero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (phase : ℂ) (u v : E) : ℝ := ‖u + phase • v‖ ^ 2 / 4

/-- With no relative phase, the zero probability reads the real overlap. -/
theorem hadamard_zero_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    hadamardZero 1 u v = 1 / 2 + (⟪u, v⟫_ℂ).re / 2 := by
  rw [hadamardZero, one_smul, norm_add_sq (𝕜 := ℂ), hu, hv]
  change ((1 : ℝ) ^ 2 + 2 * (⟪u, v⟫_ℂ).re + 1 ^ 2) / 4 = _
  ring

/-- A relative phase of `i` reads the negative imaginary overlap. -/
theorem hadamard_zero_imag {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    hadamardZero Complex.I u v = 1 / 2 - (⟪u, v⟫_ℂ).im / 2 := by
  rw [hadamardZero, norm_add_sq (𝕜 := ℂ), hu, norm_smul, Complex.norm_I, hv, inner_smul_right]
  change ((1 : ℝ) ^ 2 + 2 * (Complex.I * ⟪u, v⟫_ℂ).re + (1 * 1) ^ 2) / 4 = _
  rw [Complex.mul_re, Complex.I_re, Complex.I_im]
  ring

/-- The entry reconstructed from the two zero-outcome frequencies. -/
def reconstructEntry (p q : ℝ) : ℂ := ⟨2 * p - 1, 1 - 2 * q⟩

/-- Exact zero-outcome probabilities reconstruct the complex overlap. -/
theorem reconstruct_hadamard_overlap {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u v : E)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    reconstructEntry (hadamardZero 1 u v) (hadamardZero Complex.I u v) = ⟪u, v⟫_ℂ := by
  rw [hadamard_zero_real u v hu hv, hadamard_zero_imag u v hu hv]
  apply Complex.ext <;> simp only [reconstructEntry] <;> ring

/-- The squared error is four times the sum of the squared frequency errors. -/
theorem reconstruct_entry_error_sq (p q : ℝ) (z : ℂ) :
    ‖reconstructEntry p q - z‖ ^ 2 =
      4 * ((p - (1 / 2 + z.re / 2)) ^ 2 + (q - (1 / 2 - z.im / 2)) ^ 2) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, reconstructEntry]
  ring

/-- The reconstructed entry incurs at most the encoding error plus the
scale times the tolerated overlap error, as in Lemma 12.
The frequency budget is on the two probability errors before rescaling. -/
theorem scaled_entry_error (p q α ε η : ℝ) (z target : ℂ)
    (hα : 0 ≤ α) (hη : 0 ≤ η) (henc : ‖(α : ℂ) * z - target‖ ≤ ε)
    (hfreq : (p - (1 / 2 + z.re / 2)) ^ 2 + (q - (1 / 2 - z.im / 2)) ^ 2 ≤
      (η / 2) ^ 2) :
    ‖(α : ℂ) * reconstructEntry p q - target‖ ≤ ε + α * η := by
  have hread : ‖reconstructEntry p q - z‖ ≤ η := by
    apply (sq_le_sq₀ (norm_nonneg _) hη).mp
    rw [reconstruct_entry_error_sq]
    nlinarith only [hfreq]
  calc
    _ = ‖(α : ℂ) * (reconstructEntry p q - z) + ((α : ℂ) * z - target)‖ := by
      congr 1
      ring
    _ ≤ ‖(α : ℂ) * (reconstructEntry p q - z)‖ + ‖(α : ℂ) * z - target‖ :=
      norm_add_le _ _
    _ ≤ α * η + ε := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα]
      exact add_le_add (mul_le_mul_of_nonneg_left hread hα) henc
    _ = _ := add_comm _ _

end Qatlib.Papers.FreeFermion24.MainResults
