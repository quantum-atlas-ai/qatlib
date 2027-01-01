/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.EnergyDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sparse energy and preparation errors on one polynomial scale

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Sparse

variable {m n k : ℕ} {a b c d t x ε δ η σ : ℝ}
variable {G : Sample m} {v y z : EuclideanSpace ℂ (Site m)} {i j : Site m}


/-- Uniform bound on the norm error of the trial states. -/
def stateError (m : ℕ) := 266*small m^7

/-- Uniform bound on the energy residual of the trial states. -/
def energyError (m : ℕ) := 2000000*small m^28

/-- Energy separation corresponding to one eighth of the degree window. -/
def separation (m : ℕ) := small m^27/8

/-- Amplitude allowance for all times, in terms of the preceding bounds. -/
def leakage (m : ℕ) := 3*stateError m + 4*energyError m/separation m

/-- The separation is positive on all positive orders. -/
theorem separation_pos (hm : 0 < m) : 0 < separation m := by
  have hs := small_pos hm
  unfold separation
  positivity

/-- Scores exceeding this allowance must be close in energy. -/
theorem leakage_limit : Tendsto leakage atTop (𝓝 0) := by
  have hu : Tendsto (fun m => 3*(266*small m^7) + 64000000*small m) atTop (𝓝 0) := by
    simpa using (((small_limit.pow 7).const_mul 266).const_mul 3).add
      (small_limit.const_mul 64000000)
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  unfold leakage stateError energyError separation
  have hs := small_pos hm
  congr 1
  field_simp
  ring

/-- The state errors are at most one under the common controls. -/
theorem Controls.error_le (h : Controls G v a t) : stateError m ≤ 1 := by
  unfold stateError
  linarith [pow_le_pow_left₀ (small_pos h.1).le h.2.1 7]

/-- Uniform tolerance for the local norm correction up to three steps. -/
theorem Controls.distance {K : Matrix (Site m) (Site m) ℂ}
    (h : Controls G v a t) (hk : Dominated K (bulk G)) (i : Site m) (he : 1 ≤ b) :
    ‖localState K (ket i) b - ket i‖ ≤ stateError m := by
  have h₁ := (hk.column 1 i).trans
    (mul_le_mul_of_nonneg_left (h.short i 0) (by norm_num))
  have h₂ := (hk.column 2 i).trans
    (mul_le_mul_of_nonneg_left (h.short i 1) (by norm_num))
  have h₃ := (hk.column 3 i).trans
    (mul_le_mul_of_nonneg_left (h.short i 2) (by norm_num))
  rw [pow_one] at h₁
  refine (local_distance K (ket i) he).trans ?_
  unfold stateError
  have hp := small_pos h.1
  ring_nf at h₁ h₂ h₃
  linarith [h.lower_power (by decide : 7 ≤ 8),pow_nonneg hp.le 7]

/-- Sparse local states are true quasimodes including the full potential. -/
theorem Controls.local_mode {K P : Matrix (Site m) (Site m) ℂ}
    (h : Controls G v a t) (hk : Dominated K (bulk G)) (i : Site m)
    (hp : LocalPotential K P (ket i)) :
    Quasimode (K+P) (ket i) (localEnergy K (ket i)) (stateError m) (energyError m) := by
  refine ⟨ket_norm i,_,h.distance hk i (le_add_of_nonneg_right (sq_nonneg _)),
    (hp.error (ket_norm i)).trans ?_⟩
  have h₁ := (hk.column 1 i).trans (mul_le_mul_of_nonneg_left (by simpa only [pow_one] using h.first i) (by norm_num))
  rw [pow_one] at h₁
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) h₁ 4
  have h₄ := (hk.column 4 i).trans (mul_le_mul_of_nonneg_left (h.fourth i) (by norm_num))
  unfold energyError
  rw [← pow_mul,show 2*2 = 4 by decide]
  ring_nf at h₂ h₄
  linarith [h.lower_power (by decide : 28 ≤ 32),
    pow_nonneg (small_pos h.1).le 28]

end Sparse

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
