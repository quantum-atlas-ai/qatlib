/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.StateDynamics.DensityImagFlow.ProjectiveMaps.NormalizedTargetPrecision
public import Qatlib.Concepts.Information.Channels.ChannelTheory.Stinespring.ChannelStructureKraus
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weighted Choi probes for raw instrument flags

An entangled calibration input has amplitudes only on matching reference
and system labels. Its output differs from the ordinary Choi matrix by
known weights. Signed phase readouts recover the two components of a
coherence in a two-dimensional compression of the calibrated output.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Concepts.DensityImagFlow.ProjectiveMaps

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Foundations.PureStateMath
open scoped BigOperators ComplexOrder

/-- The outer product of the probe ket supported on matching labels.
The caller chooses its amplitudes and their normalization. -/
@[expose] public def weightedChoiProbe {d : ℕ} (w : Fin d → ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  let v : Fin d × Fin d → ℂ := fun a => if a.1 = a.2 then w a.1 else 0
  Matrix.vecMulVec v (star v)

/-- The weighted calibration input is positive, including when some
amplitudes are zero. -/
public theorem weighted_choi_probe_posSemidef {d : ℕ} (w : Fin d → ℂ) :
    (weightedChoiProbe w).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

/-- The calibration input has trace equal to the squared norm of
its system-label amplitudes. -/
public theorem weighted_choi_probe_trace {d : ℕ} (w : Fin d → ℂ) :
    Matrix.trace (weightedChoiProbe w) = ∑ i, w i * star (w i) := by
  unfold weightedChoiProbe
  rw [Matrix.trace_vecMulVec]
  simp only [dotProduct, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- Every entry of the actual amplified probe output is a Choi entry
multiplied by its known reference weights. -/
public theorem weighted_choi_probe_apply {d e : ℕ} (T : Operator d →ₗ[ℂ] Operator e)
    (w : Fin d → ℂ) (a b : Fin d × Fin e) :
    ChannelAmplification T d (weightedChoiProbe w) a b =
      (w a.1 * star (w b.1)) * ChoiMatrix T a b := by
  have hBlock : (fun i j : Fin d => weightedChoiProbe w (a.1, i) (b.1, j)) =
      (w a.1 * star (w b.1)) • matrixUnit a.1 b.1 := by
    apply Matrix.ext
    intro i j
    by_cases hi : a.1 = i <;> by_cases hj : b.1 = j <;>
      simp [weightedChoiProbe, Matrix.vecMulVec_apply, matrixUnit,
        Matrix.smul_apply, smul_eq_mul, hi, hj]
  change T (fun i j : Fin d => weightedChoiProbe w (a.1, i) (b.1, j)) a.2 b.2 = _
  rw [hBlock, map_smul]
  simp only [Matrix.smul_apply, smul_eq_mul, ChoiMatrix]

/-- Exact full calibrated output with nonzero weights determines the
entire raw linear branch, and thus its output on every application
reference. The hypothesis is equality of matrices, not just masses. -/
public theorem eq_branch_of_weighted_choi_probe {d e : ℕ}
    (S T : Operator d →ₗ[ℂ] Operator e) (w : Fin d → ℂ)
    (hw : ∀ i, w i ≠ 0)
    (h : ChannelAmplification S d (weightedChoiProbe w) =
      ChannelAmplification T d (weightedChoiProbe w)) : S = T := by
  have hChoi : ChoiMatrix S = ChoiMatrix T := by
    apply Matrix.ext
    intro a b
    have hab := congrArg (fun M : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ => M a b) h
    rw [weighted_choi_probe_apply, weighted_choi_probe_apply] at hab
    have hb : star (w b.1) ≠ 0 := by
      intro hz
      apply hw b.1
      simpa using congrArg star hz
    exact mul_left_cancel₀ (mul_ne_zero (hw a.1) hb) hab
  apply LinearMap.ext
  intro A
  apply Matrix.ext
  intro a b
  rw [apply_eq_choiSum, apply_eq_choiSum, hChoi]

/-- Joint Born weight of the phase vector `(1, u) / √2` on a raw
two-mode compression. For the four phases used below the vector
has norm one. -/
@[expose] public def phaseProbeWeight (B : Matrix (Fin 2) (Fin 2) ℂ) (u : ℂ) : ℝ :=
  let v : Fin 2 → ℂ := ![1, u]
  ((star v) ⬝ᵥ (B *ᵥ v)).re / 2

private theorem phaseProbeWeight_entries (B : Matrix (Fin 2) (Fin 2) ℂ) (u : ℂ) :
    phaseProbeWeight B u =
      (B 0 0 + u * B 0 1 + star u * B 1 0 + (star u * u) * B 1 1).re / 2 := by
  unfold phaseProbeWeight
  apply congrArg (fun z : ℂ => z.re / 2)
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- The two signed pairs of real Born weights recover the real and
imaginary parts of a raw Hermitian coherence with the calibrated
phase convention. -/
public theorem phase_probe_signed_coherence (B : Matrix (Fin 2) (Fin 2) ℂ)
    (hB : B 1 0 = star (B 0 1)) :
    phaseProbeWeight B 1 - phaseProbeWeight B (-1) = 2 * (B 0 1).re ∧
      phaseProbeWeight B Complex.I - phaseProbeWeight B (-Complex.I) = -2 * (B 0 1).im := by
  constructor <;>
    norm_num [phaseProbeWeight_entries, hB, Complex.star_def, Complex.add_re, Complex.neg_re,
      Complex.neg_im, Complex.mul_re] <;> ring

end Qatlib.Concepts.DensityImagFlow.ProjectiveMaps
