/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SpectralAmp17.MainResults.CountedSpectralAmplification
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counted spectral amplification consumer

A two-level Hamiltonian with eigenvalues `±5/13` is encoded by rational rotations on
a flag qubit. The tests compile its cubic response, amplify both levels by `13/10`,
and amplify the isolated negative level in the window `[-1, -1/4]`.
-/

set_option autoImplicit false

open Matrix Polynomial
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Papers.SpectralAmp17.MainResults.CountedSpectralAmplification
open scoped Matrix.Norms.L2Operator

namespace QatlibTests.SpectralAmp17Amplification

/-- A diagonal signal with two distinct nonzero energies. -/
private noncomputable def signal : Matrix Bool Bool ℂ :=
  diagonal fun s => if s then 5 / 13 else -(5 / 13)

/-- Each system label controls a real rotation with cosine equal to its signal eigenvalue. -/
private noncomputable def oracle : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  fun (b, s) (c, t) =>
    if s = t then
      if b = c then signal s s else if b then 12 / 13 else -(12 / 13)
    else 0

/-- The frame embeds a system state with flag initialized to false. -/
private def frame : Matrix (Bool × Bool) Bool ℂ :=
  fun (b, s) t => if b = false ∧ s = t then 1 else 0

/-- The signal is real diagonal, hence Hermitian. -/
private theorem signal_hermitian : signal.IsHermitian := by
  ext s t
  cases s <;> cases t <;> norm_num [signal, diagonal_apply, conjTranspose_apply]

/-- The rotation oracle with the false flag compresses to the stated signal. -/
private theorem signal_encoding : ProjectedUnitaryEncoding signal oracle frame frame := by
  have hframe : IsIsometry frame := by
    unfold IsIsometry
    ext s t
    cases s <;> cases t <;>
      norm_num [frame, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
        Fintype.sum_bool, Matrix.one_apply]
  refine ⟨?_, hframe, hframe, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    change oracleᴴ * oracle = 1
    ext ⟨b, s⟩ ⟨c, t⟩
    cases b <;> cases s <;> cases c <;> cases t <;>
      norm_num [oracle, signal, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
        Fintype.sum_bool, diagonal_apply, Matrix.one_apply, map_ofNat]
  · unfold compress
    ext s t
    cases s <;> cases t <;>
      norm_num [oracle, signal, frame, Matrix.mul_apply, conjTranspose_apply,
        Fintype.sum_prod_type, Fintype.sum_bool, diagonal_apply]

/-- The two-level signal has spectral norm at most five thirteenths. -/
private theorem signal_norm_le : ‖signal‖ ≤ (5 / 13 : ℝ) := by
  unfold signal
  rw [Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 13)).mpr
  intro b
  cases b <;>
    norm_num [show ‖(5 / 13 : ℂ)‖ = (5 / 13 : ℝ) by rw [norm_div]; norm_num]

example : HasCountedEncoding (signal ^ 3) oracle frame 3 := by
  have h := counted_polynomial_transform signal_hermitian signal_encoding (X ^ 3) 3
    (by simp) (by norm_num [HasRealParity, pow_comp]; ring)
    (by
      intro x hx
      simp only [eval_pow, eval_X, abs_pow]
      exact pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx))
  simpa using h

example :
    ∃ (B : Matrix Bool Bool ℂ) (d : ℕ), 0 < d ∧ HasCountedEncoding B oracle frame d ∧
      ‖B - ((13 / 10 : ℝ) : ℂ) • signal‖ ≤ (1 / 100 : ℝ) := by
  obtain ⟨p, d, hd, h⟩ :=
    uniform_spectral_amplification (5 / 13) (1 / 100) (by norm_num) (by norm_num)
  have hscale : ((2 * (5 / 13) : ℝ)⁻¹ : ℂ) = ((13 / 10 : ℝ) : ℂ) := by norm_num
  have hresult := h signal_hermitian signal_encoding signal_norm_le
  rw [hscale] at hresult
  exact ⟨aeval signal (p.map Complex.ofRealHom), d, hd, hresult⟩

example :
    (-5 / 13 : ℝ) ∈ Set.Icc (-1 : ℝ) (-1 / 4) ∧
      (5 / 13 : ℝ) ∉ Set.Icc (-1 : ℝ) (-1 / 4) := by
  norm_num

example :
    ∃ (B : Matrix Bool Bool ℂ) (d : ℕ), 0 < d ∧ HasCountedEncoding B oracle frame d ∧
      let P := lowEnergyProjector signal signal_hermitian (3 / 4)
      let target := hermitianFunction signal signal_hermitian (fun x => ((x + 1 - 3 / 4) / (3 / 4) : ℝ))
      ‖P * (B - target) * P‖ ≤ (1 / 100 : ℝ) := by
  obtain ⟨p, d, hd, h⟩ :=
    low_energy_spectral_amplification (3 / 4) (1 / 100) (by norm_num) (by norm_num)
      (by norm_num)
  exact ⟨aeval signal (p.map Complex.ofRealHom), d, hd, h signal_hermitian signal_encoding⟩

#print axioms counted_polynomial_transform
#print axioms uniform_spectral_amplification
#print axioms low_energy_spectral_amplification

end QatlibTests.SpectralAmp17Amplification
