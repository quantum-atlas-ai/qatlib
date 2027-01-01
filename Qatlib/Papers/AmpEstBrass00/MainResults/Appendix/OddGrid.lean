/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.OffGridQPE
public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.Theorem13K2WindowQuan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# All-marked counting at an odd phase-estimation resolution
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Appendix

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Papers.AmpEstBrass00.OffGridQPE
open Qatlib.Foundations.PureStateMath

variable {N M k : ℕ}

/-- Born mass of an actual counting label under uniform preparation. -/
def mass (hN : 0 < N) (S : Finset (Fin N)) (hM : 2 ≤ M) (z : Fin M) : ℝ :=
  (aeLaw M (QFTMatrix N) (⟨0,hN⟩ : Fin N) S (qftMatrix_unitary hN) hM).prob z

theorem nonnegative (hN : 0 < N) (S : Finset (Fin N)) (hM : 2 ≤ M) (z : Fin M) :
    0 ≤ mass hN S hM z :=
  (aeLaw M (QFTMatrix N) (⟨0,hN⟩ : Fin N) S (qftMatrix_unitary hN) hM).nonneg z

theorem total (hN : 0 < N) (S : Finset (Fin N)) (hM : 2 ≤ M) :
    ∑ z, mass hN S hM z = 1 :=
  (aeLaw M (QFTMatrix N) (⟨0,hN⟩ : Fin N) S (qftMatrix_unitary hN) hM).sum_one

theorem odd_half_sine (h : Odd M) :
    Real.sin ((M:ℝ) * (1/2) * pi) ^ 2 = 1 := by
  obtain ⟨r, rfl⟩ := h
  push_cast
  rw [show (2 * (r:ℝ) + 1) * (1/2) * pi = pi/2 + r * pi by ring,
    Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one, ← pow_mul, mul_comm r 2, pow_mul]
  norm_num

theorem half_distance (M : ℕ) (h : 0 < M) :
    phaseDistance (1/2) (((⟨0,h⟩ : Fin M).val:ℝ)/M) = 1/2 := by
  norm_num [phaseDistance]

theorem full_mass (hN : 0 < N) (hM : 2 ≤ M) (z : Fin M) :
    mass hN univ hM z = ‖qpeKernel M (1/2) z‖^2 := by
  unfold mass
  apply aeLaw_one_mass
  rw [prepared_qft_mark_mass N hN univ, card_univ, Fintype.card_fin]
  exact div_self (by positivity)

/-- On a nonempty all-marked input the zero label has positive
probability at every odd grid size at least three. -/
theorem odd_zero (hN : 0 < N) (hM : 2 ≤ M) (h : Odd M) :
    mass hN univ hM (⟨0, by omega⟩ : Fin M) = 1 / (M:ℝ)^2 := by
  have hp : 0 < M := by omega
  have hd := half_distance M hp
  rw [full_mass, offgrid_phase_mass_formula M _ hp _ (hd.symm ▸ (by norm_num : (0:ℝ)<1/2)),
    hd, odd_half_sine h, one_div_mul_eq_div, Real.sin_pi_div_two]
  norm_num

end Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
