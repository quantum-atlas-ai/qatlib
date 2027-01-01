/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.Cooling
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Scale and first-order coefficients in DB-QITE

The fixed version of [GluzaEtAl2024ImagDBrak] needs two qualifications.
The step cap in Theorem 16 uses an energy scale assumption in the proof.
The fidelity expansion in Eq. (25) needs a factor of the input fidelity.
Both qualifications can be tested on a single qubit prepared by a Hadamard.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults

open Filter Matrix Qatlib.Foundations.PureStateMath
open scoped Asymptotics Topology Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {lam : ι → ℝ} {ψ : ι → ℂ} {L : ℝ}

/-- As the step approaches zero through positive values, the unique linear
coefficient of the ground-state fidelity with quadratic error is `2 E F`. -/
theorem dbqite_fidelity_linear_iff (hψ : IsState ψ) (hL : 1 ≤ L)
    (z : ι) (hz : lam z = 0) (hlam : ∀ i, lam i ∈ Set.Icc 0 L) (c : ℝ) :
    ((fun s => weight (dbqiteNext lam s ψ) z - (weight ψ z + c*s))
      =O[𝓝[>] (0 : ℝ)] fun s => s^2) ↔ c = 2 * expectedEnergy lam ψ * weight ψ z := by
  let a := 2 * expectedEnergy lam ψ * weight ψ z
  have hcorr : (fun s => weight (dbqiteNext lam s ψ) z - (weight ψ z + a*s))
      =O[𝓝[>] (0 : ℝ)] fun s => s^2 := by
    apply Asymptotics.IsBigO.of_bound (5/2 * L^2 * expectedEnergy lam ψ * weight ψ z)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hb := dbqite_fidelity_remainder hψ (le_of_lt (show 0 < s from hs)) hL z hz hlam
    unfold a
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s), abs_le]
    constructor <;> linarith only [hb.1, hb.2]
  refine ⟨fun h => ?_, fun hc => hc.symm ▸ hcorr⟩
  have hlim := ((h.sub hcorr).trans_isLittleO
    ((Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (show 1 < 2 by decide)).mono
      nhdsWithin_le_nhds)).tendsto_div_nhds_zero
  have hz' : Tendsto (fun _ : ℝ => a - c) (𝓝[>] 0) (𝓝 0) := by
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    apply (div_eq_iff (ne_of_gt (show 0 < s from hs))).mpr
    ring
  exact (sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hz')).symm

private theorem plus_weight (i : Bool) : weight Plus i = 1/2 := by
  rw [weight, Plus, hadamard_apply_false, Complex.normSq_eq_norm_sq, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs, Real.sq_sqrt (by norm_num), one_div]

private theorem plus_state : IsState Plus := (isState_iff_normalized _).mpr normalized_plus

/-- For the equal superposition with energies zero and one, the slope
`2 E` printed in Eq. (25) leaves a residual exceeding every quadratic bound near zero. -/
theorem eq25_fidelity_counterexample :
    let lam : Bool → ℝ := fun i => if i then 1 else 0
    IsState Plus ∧ weight Plus false = 1/2 ∧ expectedEnergy lam Plus = 1/2 ∧
      ¬ ((fun s => weight (dbqiteNext lam s Plus) false -
        (weight Plus false + 2 * expectedEnergy lam Plus * s))
        =O[𝓝[>] (0 : ℝ)] fun s => s^2) := by
  intro lam
  have hE : expectedEnergy lam Plus = 1/2 := by
    norm_num [expectedEnergy, Fintype.sum_bool, lam, plus_weight]
  refine ⟨plus_state, plus_weight _, hE, ?_⟩
  rw [dbqite_fidelity_linear_iff plus_state (le_refl 1) false (show lam false = 0 by rfl)
    (by intro i; cases i <;> simp [lam])]
  norm_num [hE, plus_weight]

/-- Without the proof's lower bound on the energy scale the step cap in
Theorem 16 can demand a negative output energy for a positive Hamiltonian.
Even `√s ‖H‖ ≤ 1` holds in this example. The norm is the ℓ² operator norm. -/
theorem theorem16_scale_counterexample :
    let lam : Bool → ℝ := fun i => if i then 1/16 else 0
    let L := ‖diagHam lam‖
    let E := expectedEnergy lam Plus
    let V := energyVariance lam Plus
    let ε := 1 - weight Plus false
    let s : ℝ := 40
    IsState Plus ∧ L = 1/16 ∧ ε = 1/2 ∧ E = 1/32 ∧ V = 1/1024 ∧
      0 < s ∧ s ≤ 2 * V / (5 * ε * L^4) ∧ Real.sqrt s * L ≤ 1 ∧
      E - s*V = -1/128 ∧ E - s*V < expectedEnergy lam (dbqiteNext lam s Plus) := by
  intro lam L E V ε s
  have hL : L = 1/16 := by
    unfold L diagHam
    rw [Matrix.l2_opNorm_diagonal]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      cases i <;> norm_num [lam]
    · simpa [lam] using norm_le_pi_norm (fun i => (lam i : ℂ)) true
  have he : ε = 1/2 := by norm_num [ε, plus_weight]
  have hE : E = 1/32 := by
    norm_num [E, expectedEnergy, Fintype.sum_bool, lam, plus_weight]
  have hV : V = 1/1024 := by
    norm_num [V, energyVariance, expectedEnergy, secondMoment, Fintype.sum_bool, lam, plus_weight]
  refine ⟨plus_state, hL, he, hE, hV, by norm_num [s], by norm_num [hV, he, hL, s],
    ?_, by norm_num [hV, hE, s], ?_⟩
  · have h : Real.sqrt s ≤ 16 := (Real.sqrt_le_iff.mpr (by norm_num [s]))
    rw [hL]
    linarith
  · have hp := (expectedEnergy_mem (dbqiteNext_isState lam plus_state s)
      (show ∀ i, lam i ∈ Set.Icc 0 1 by intro i; cases i <;> norm_num [lam])).1
    exact lt_of_lt_of_le (by norm_num [hE, hV, s]) hp

end Qatlib.Papers.ImagDBrak24.MainResults
