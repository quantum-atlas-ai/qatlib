/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Optimization.Variational.GradientOracle.ReadoutWindow.FiniteFourierPeak
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
import Mathlib.Tactic

/-!
# Overlap of the two eigenphase records

[KayeLaflammeMosca2007], Eq. (8.4.2), printed p. 175. The two eigenphases of an
amplitude-amplification iterate are ±2θ. After the controlled powers, the
control-register vectors are phase ramps on a uniform state. Applying the
same inverse Fourier transform to both preserves their overlap.
-/

@[expose] public section

namespace Qatlib.Papers.KayeLafMos07

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GradientOracle.ReadoutWindow

/-- Uniform control register after kickback from an eigenvalue exp(iφ). -/
noncomputable def phaseRecord (M : ℕ) (φ : ℝ) : QState (Fin M) :=
  fun j => Uniform (Fin M) j * Complex.exp (Complex.I * φ) ^ j.val

/-- The overlap of the two eigenphase records, after any common unitary
readout, equals the normalized finite Fourier sum at their phase difference. -/
theorem opposite_phase_overlap {M : ℕ} (hM : 1 ≤ M) (θ : ℝ)
    (U : Matrix (Fin M) (Fin M) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin M) ℂ) :
    Inner (ApplyGate U (phaseRecord M (-2 * θ))) (ApplyGate U (phaseRecord M (2 * θ))) =
      fourierAmp M (2 * M * θ / Real.pi) := by
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hs : ((Real.sqrt (M : ℝ) : ℂ)) ^ 2 = (M : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
  have hc : (starRingEnd ℂ) (Complex.exp (Complex.I * ((-2 * θ : ℝ) : ℂ))) *
      Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) = zeta M (2 * M * θ / Real.pi) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    unfold zeta
    congr 1
    push_cast
    simp only [map_mul, map_neg, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    have hmC : (M : ℂ) ≠ 0 := natCast_ne_zero hM
    field_simp [hmC]
    ring
  rw [inner_applyGate hU, inner_apply, fourierAmp, ← Fin.sum_univ_eq_sum_range,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [phaseRecord, Uniform, Fintype.card_fin, map_mul, map_pow, map_inv₀,
    Complex.conj_ofReal]
  rw [← hc, mul_pow]
  have hweight : ((Real.sqrt (M : ℝ) : ℂ))⁻¹ * ((Real.sqrt (M : ℝ) : ℂ))⁻¹ =
      (M : ℂ)⁻¹ := by rw [← mul_inv, ← sq, hs]
  rw [← hweight]
  ring

/-- At θ=π/2−π/(4M), the two records have overlap at least 2/π for every
positive grid size. The same obstruction occurs along power-of-two grids. -/
theorem endpoint_overlap_lower {M : ℕ} (hM : 1 ≤ M)
    (U : Matrix (Fin M) (Fin M) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin M) ℂ) :
    let θ := Real.pi / 2 - Real.pi / (4 * M)
    Real.pi / 4 ≤ θ ∧ θ < Real.pi / 2 ∧
      2 / Real.pi ≤ ‖Inner (ApplyGate U (phaseRecord M (-2 * θ)))
        (ApplyGate U (phaseRecord M (2 * θ)))‖ := by
  dsimp only
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hp : (0 : ℝ) < M := by linarith
  have hd : Real.pi / (4 * M) ≤ Real.pi / 4 := by
    apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
    linarith
  refine ⟨by linarith, sub_lt_self _ (by positivity), ?_⟩
  rw [opposite_phase_overlap hM _ U hU]
  rw [show 2 * (M : ℝ) * (Real.pi / 2 - Real.pi / (4 * M)) / Real.pi =
    -(1 / 2) + M by field_simp; ring, fourierAmp_period M _ hM]
  exact fourierAmp_norm_ge_two_div_pi M _ hM (by norm_num) (by norm_num)

end Qatlib.Papers.KayeLafMos07
