/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DiscreteClock22.MainResults.ClockCutoffLCU
public import Qatlib.Papers.DiscreteClock22.MainResults.ClockStep
public import Qatlib.Papers.DiscreteClock22.MainResults.GaussianMesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite high-frequency cutoff bound for the cyclic clock

In [DiscreteClock22], Eqs. (95)–(96) remove high frequencies of the free
clock evolution. Parseval bounds the resulting error by the input tail.
A cyclic second difference provides a fourth-power tail bound with an
explicit grid-size factor. For the sampled Gaussian, the finite bound
retains the separate contribution of the periodic seam.
-/

set_option autoImplicit false

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Foundations.PhaseGeometry.PhaseTaylor (phase norm_phase arc_le_chord)
open scoped BigOperators

namespace Qatlib.Papers.DiscreteClock22.MainResults

variable {N : ℕ} [NeZero N]

/-- The squared Fourier mass of the omitted cyclic frequencies. -/
noncomputable def cutoffTail (J : ℕ) (u : ZMod N → ℂ) : ℝ :=
  ∑ k, if J < min k.val (N - k.val) then Complex.normSq (zmodQFT u k) else 0

/-- The free clock evolution with the frequencies outside the cutoff set to zero. -/
noncomputable def clockCutEvolve (J : ℕ) (δ t : ℝ) (u : ZMod N → ℂ) : ZMod N → ℂ :=
  zmodQFTInv (fun k => phase (t * clockCutoff J δ k) * zmodQFT u k)

/-- The truncated free evolution uses the same position-space generator
that appears in the clock term of the joint LCU block encoding. -/
theorem cutoff_gate_run (J : ℕ) (T t : ℝ) (u : ZMod N → ℂ) :
    HamiltonianEvolution (clockCutoffOp J T) (-t) *ᵥ u = clockCutEvolve J (T / (N : ℝ)) t u := by
  let w := clockCutoff (N := N) J (T / (N : ℝ))
  let f := fun k : ZMod N => phase (t * w k)
  change HamiltonianEvolution (zmodQFTGateᴴ * Matrix.diagonal (fun k => (w k : ℂ)) * zmodQFTGate)
    (-t) *ᵥ u = _
  rw [← clock_phase_exp w t, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hd (v : ZMod N → ℂ) : Matrix.diagonal f *ᵥ v = fun k => f k * v k :=
    funext (Matrix.mulVec_diagonal f v)
  change zmodQFTGateᴴ *ᵥ (Matrix.diagonal f *ᵥ (zmodQFTGate *ᵥ u)) = _
  rw [hd]
  change ApplyGate zmodQFTGateᴴ (fun k => f k * ApplyGate zmodQFTGate u k) = _
  rw [applyGate_zmodQFTGate, applyGate_zmodQFTGate_conjTranspose]
  rfl

private theorem clock_qft_norm (u : ZMod N → ℂ) :
    (∑ j, Complex.normSq (u j)) = ∑ k, Complex.normSq (zmodQFT u k) := by
  rw [← applyGate_zmodQFTGate]
  exact (sum_normSq_mulVec_of_mem_unitaryGroup (zmodQFTGate_unitary (NeZero.pos N)) u).symm

/-- The squared error between the two physical free evolutions is at most
four times the removed frequency mass, uniformly in their duration. -/
theorem cutoff_evolve (J : ℕ) (δ t : ℝ) (u : ZMod N → ℂ) :
    (∑ j, Complex.normSq (clockEvolve δ t u j - clockCutEvolve J δ t u j)) ≤ 4 * cutoffTail J u := by
  let e := fun j => clockEvolve δ t u j - clockCutEvolve J δ t u j
  have hsub (a b : ZMod N → ℂ) : zmodQFT (fun j => a j - b j) =
      fun k => zmodQFT a k - zmodQFT b k := by
    rw [← applyGate_zmodQFTGate, ← applyGate_zmodQFTGate, ← applyGate_zmodQFTGate]
    exact Matrix.mulVec_sub _ _ _
  change (∑ j, Complex.normSq (e j)) ≤ 4 * cutoffTail J u
  rw [clock_qft_norm e, cutoffTail, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have he : zmodQFT e k =
      (phase (t * clockFreq δ k) - phase (t * clockCutoff J δ k)) * zmodQFT u k := by
    dsimp only [e]
    rw [hsub, clockEvolve, clockCutEvolve, zmodQFT_zmodQFTInv, zmodQFT_zmodQFTInv]
    exact (sub_mul _ _ _).symm
  rw [he, Complex.normSq_mul]
  by_cases hk : J < min k.val (N - k.val)
  · rw [ite_eq_left hk]
    apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
    rw [Complex.normSq_eq_norm_sq]
    have hp := (norm_sub_le (phase (t * clockFreq δ k)) (phase (t * clockCutoff J δ k))).trans_eq
      (by rw [norm_phase, norm_phase, show (1 : ℝ) + 1 = 2 from by norm_num])
    nlinarith [norm_nonneg (phase (t * clockFreq δ k) - phase (t * clockCutoff J δ k))]
  · rw [ite_eq_right hk, clockCutoff, ite_eq_left (Nat.le_of_not_gt hk)]
    simp

/-- At an omitted frequency, the one-step chord has a lower bound in
terms of the first excluded index and the grid size. -/
theorem cutoff_chord (J : ℕ) (k : ZMod N) (hk : J < min k.val (N - k.val)) :
    4 * ((J : ℝ) + 1) / N ≤ ‖phase (clockAngle k) - 1‖ := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hπ : 0 < Real.pi := Real.pi_pos
  have hs : (J : ℝ) + 1 ≤ |(k.valMinAbs : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, clock_abs_index]
    exact_mod_cast (Nat.succ_le_of_lt hk)
  have h := arc_le_chord (clockAngle k) (angle_le_pi k)
  have hangle : |clockAngle k| = 2 * Real.pi * |(k.valMinAbs : ℝ)| / (N : ℝ) := by
    unfold clockAngle
    rw [abs_div, abs_of_pos hN, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hπ]
  rw [hangle] at h
  have hm := (div_le_iff₀ hN).mp h
  apply (div_le_iff₀ hN).mpr
  apply le_of_mul_le_mul_left _ (by positivity : 0 < Real.pi / 2)
  calc
    _ = (2 * Real.pi) * ((J : ℝ) + 1) := by ring
    _ ≤ (2 * Real.pi) * |(k.valMinAbs : ℝ)| := mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ (Real.pi / 2 * ‖phase (clockAngle k) - 1‖) * (N : ℝ) := hm
    _ = _ := by ring

/-- The finite tail mass decays at least as the fourth power of the
cutoff index for an input with a controlled cyclic second difference. -/
theorem cutoff_tail_bound (J : ℕ) (u : ZMod N → ℂ) :
    cutoffTail J u ≤ (∑ j, Complex.normSq (clockSecond u j)) / (4 * ((J : ℝ) + 1) / N) ^ 4 := by
  let b : ℝ := 4 * ((J : ℝ) + 1) / N
  have hn : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hb : 0 < b := by dsimp only [b]; positivity
  change cutoffTail J u ≤ (∑ j, Complex.normSq (clockSecond u j)) / b ^ 4
  apply (le_div_iff₀ (pow_pos hb _)).mpr
  rw [clock_qft_norm, cutoffTail, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : J < min k.val (N - k.val)
  · rw [ite_eq_left hk, second_qft, Complex.normSq_mul, Complex.normSq_eq_norm_sq ((phase (clockAngle k) - 1) ^ 2),
      norm_pow, ← pow_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le (cutoff_chord J k hk) 4) (Complex.normSq_nonneg _)
  · rw [ite_eq_right hk, zero_mul]
    exact Complex.normSq_nonneg _

/-- Explicit squared error for the Gaussian input, with the finite
interior and seam terms and the fourth-power frequency suppression. -/
theorem gauss_cutoff (J : ℕ) (δ σ t : ℝ) (c : ZMod N)
    (hδ : 0 < δ) (hσ : 0 < σ) (hlo : 2 ≤ σ / δ) (hhi : σ / δ ≤ N) (hN : 6 ≤ N) :
    let u := gaussState δ σ c
    (∑ j, Complex.normSq (clockEvolve δ t u j - clockCutEvolve J δ t u j)) ≤
      4 * ((2 * Real.exp 2) * (δ / σ) *
        ((N : ℝ) * (6 * (δ / σ) ^ 2) ^ 2 +
          2 * (4 * sampleGauss (δ / σ) ((N : ℝ) / 2 - 2)) ^ 2)) / (4 * ((J : ℝ) + 1) / N) ^ 4 := by
  dsimp only
  have hNrm := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mpr (gauss_norm c hδ hσ hlo hhi)
  rw [mul_pow, Real.sq_sqrt (show 0 ≤ 2 * Real.exp 2 by positivity),
    Real.sq_sqrt (div_nonneg hδ.le hσ.le)] at hNrm
  apply (cutoff_evolve J δ t _).trans
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (cutoff_tail_bound J _).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  exact (gauss_second_mesh δ σ (div_nonneg hδ.le hσ.le) c hN).trans
    (mul_le_mul_of_nonneg_right hNrm (by positivity))

/-- On the mesh of duration `T`, the cutoff part of the actual clock
Hamiltonian has the same duration-uniform Gaussian error estimate. -/
theorem cutoff_op_gauss (J : ℕ) (T σ t : ℝ) (c : ZMod N)
    (hT : 0 < T) (hσ : 0 < σ) (hlo : 2 ≤ σ / (T / (N : ℝ)))
    (hhi : σ / (T / (N : ℝ)) ≤ N) (hN : 6 ≤ N) :
    let δ := T / (N : ℝ)
    let u := gaussState δ σ c
    (∑ j, Complex.normSq ((HamiltonianEvolution (clockGen δ) (-t) *ᵥ u) j -
        (HamiltonianEvolution (clockCutoffOp J T) (-t) *ᵥ u) j)) ≤
      4 * ((2 * Real.exp 2) * (δ / σ) *
        ((N : ℝ) * (6 * (δ / σ) ^ 2) ^ 2 +
          2 * (4 * sampleGauss (δ / σ) ((N : ℝ) / 2 - 2)) ^ 2)) / (4 * ((J : ℝ) + 1) / N) ^ 4 := by
  dsimp only
  rw [← clock_free_exp, clock_free_run, cutoff_gate_run]
  have hn : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  exact gauss_cutoff J _ σ t c (div_pos hT hn) hσ hlo hhi hN

/-- The clock's omitted-frequency contribution has an explicit inverse
fourth-power error in the cutoff at fixed mesh, with separated interior
and seam coefficients depending on `T / σ` and the number of clock sites. -/
theorem cutoff_mesh_rate (J : ℕ) (T σ t : ℝ) (c : ZMod N)
    (hT : 0 < T) (hσ : 0 < σ) (hlo : 2 ≤ σ / (T / (N : ℝ)))
    (hhi : σ / (T / (N : ℝ)) ≤ N) (hN : 6 ≤ N) :
    let x := T / σ
    let u := gaussState (T / (N : ℝ)) σ c
    (∑ j, Complex.normSq ((HamiltonianEvolution (clockGen (T / (N : ℝ))) (-t) *ᵥ u) j -
        (HamiltonianEvolution (clockCutoffOp J T) (-t) *ᵥ u) j)) ≤
      Real.exp 2 * ((9 / 8) * x ^ 5 + x * (N : ℝ) ^ 3 *
        (sampleGauss (x / (N : ℝ)) ((N : ℝ) / 2 - 2)) ^ 2) / ((J : ℝ) + 1) ^ 4 := by
  dsimp only
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hj : (J : ℝ) + 1 ≠ 0 := by positivity
  apply (cutoff_op_gauss J T σ t c hT hσ hlo hhi hN).trans_eq
  rw [show T / (N : ℝ) / σ = T / σ / (N : ℝ) by ring]
  generalize sampleGauss (T / σ / (N : ℝ)) ((N : ℝ) / 2 - 2) = g
  field_simp [hn, hj, hσ.ne']
  ring

end Qatlib.Papers.DiscreteClock22.MainResults
