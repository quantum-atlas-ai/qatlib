/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.ManyBody.Fields.SpinorSampling.Model.CovariantGridLoss
public import Qatlib.Concepts.ManyBody.Fields.SpinorSampling.Model.BornCurrentRecords
public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.ChannelHelpers.RankOneTraceNormEquality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Finite readout of Euclidean spinor fields

Each site supplies two complex amplitudes with joint squared mass `1/M`, using the
`1/√M` encoding of [Su2024SCWF], Equation (9). The current law is the actual mixed
interference readout, and the spin readout resolves the Pauli coordinates underlying
the source Hopf vector. A trace norm estimate controls local density perturbations
from changes in sitewise norm-preserving preparations.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.ReceivedStats.SignedCollisionStatistics

namespace Qatlib.Concepts.SpinorSampling.Model

noncomputable section

variable {S : Type*}

/-- Real coordinates of the local spinor with the two components indexed by a bit. -/
def UnitSpinorField.re (ψ : UnitSpinorField S) (b : Bool) (x : S) : ℝ := (ψ.value x b).re

/-- Imaginary coordinates of the local spinor with the two components indexed by a bit. -/
def UnitSpinorField.im (ψ : UnitSpinorField S) (b : Bool) (x : S) : ℝ := (ψ.value x b).im

/-- A locally normalized spinor has four real coordinates with squared sum one. -/
theorem UnitSpinorField.coord_unit (ψ : UnitSpinorField S) (x : S) :
    ψ.re false x ^ 2 + ψ.im false x ^ 2 + ψ.re true x ^ 2 + ψ.im true x ^ 2 = 1 := by
  have h := congrArg (fun t : ℝ => t ^ 2) (ψ.unit x)
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_bool, Complex.sq_norm,
    Complex.normSq_apply, one_pow] at h
  dsimp [UnitSpinorField.re, UnitSpinorField.im]
  linear_combination h

/-- The signed central-current statistic before division by the grid spacing. -/
def centralCurrentMean (ψ : UnitSpinorField S) (e : S ≃ S) (x : S) : ℝ :=
  (current (ψ.value x) (ψ.value (e x)) - current (ψ.value x) (ψ.value (e.symm x))) / 2

/-- For a nonzero step, dividing the readout mean by the step gives the stencil current. -/
theorem stencil_current_eq_mean_div (ψ : UnitSpinorField S) (e : S ≃ S)
    (h : ℝ) (hh : h ≠ 0) (x : S) :
    current (ψ.value x) (stencil e h ψ.value x) = centralCurrentMean ψ e x / h := by
  simp only [current_eq_coordinates, stencil, centralCurrentMean, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.sub_re, Complex.sub_im]
  field_simp
  ring

/-- The signed interference mean determines both current terms in the complete normalized
stencil residual. The squared derivative energy remains in the covariant regularizer. -/
theorem stencil_residual_eq_record_mean (ψ : UnitSpinorField S) (e : S ≃ S)
    (h κ ε u : ℝ) (hh : h ≠ 0) (hκ : κ ≠ 0) (x : S) :
    physicalResidual κ ε u (ψ.value x) (stencil e h ψ.value x) / κ ^ 2 =
      (centralCurrentMean ψ e x / h - u / κ) ^ 2 +
        ε ^ 2 * (‖stencil e h ψ.value x‖ ^ 2 - (centralCurrentMean ψ e x / h) ^ 2) := by
  rw [physical_residual_div_sq κ ε u hκ, normalizedResidual,
    horizontal_norm_sq _ _ (ψ.unit x), stencil_current_eq_mean_div ψ e h hh x]

/-- The readout axes are the Pauli order `(X, Y, Z)` of the source Hopf vector. -/
def readoutSpin (z : Spinor) (p : Fin 3) : ℝ :=
  if p = 0 then hopfSpin z 2 else if p = 1 then -hopfSpin z 1 else hopfSpin z 0

/-- The Pauli means agree with the actual Hopf coordinates, including the source `-Y` sign. -/
theorem readout_spin_eq_pauli (ψ : UnitSpinorField S) (p : Fin 3) (x : S) :
    readoutSpin (ψ.value x) p = Qatlib.Concepts.SpinorSampling.Model.pauliField
      (ψ.re false) (ψ.im false) (ψ.re true) (ψ.im true) p x := by
  fin_cases p <;> simp [readoutSpin, hopfSpin, Qatlib.Concepts.SpinorSampling.Model.pauliField,
    UnitSpinorField.re, UnitSpinorField.im, Complex.sq_norm, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]
  all_goals ring

variable [Fintype S]

/-- Euclidean amplitude vector in the joint site and spin computational basis. -/
def encodedField (ψ : UnitSpinorField S) : EuclideanSpace ℂ (S × Bool) :=
  WithLp.toLp 2 (fun r : S × Bool => ψ.value r.1 r.2 / (Real.sqrt (Fintype.card S) : ℂ))

/-- Measuring the encoded field in the computational basis gives uniform site mass. -/
theorem encoded_field_site_mass (ψ : UnitSpinorField S) (x : S) :
    (∑ b : Bool, ‖encodedField ψ (x, b)‖ ^ 2) = 1 / (Fintype.card S : ℝ) := by
  have h := congrArg (fun t : ℝ => t ^ 2) (ψ.unit x)
  rw [EuclideanSpace.norm_sq_eq, one_pow] at h
  simp only [encodedField, PiLp.toLp_apply, norm_div, div_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _), ← Finset.sum_div, h]

variable [Nonempty S]

/-- The encoded field is globally normalized as a consequence of its local normalization. -/
theorem norm_encoded_field (ψ : UnitSpinorField S) : ‖encodedField ψ‖ = 1 := by
  have hM : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp_rw [encoded_field_site_mass]
  simp [nsmul_eq_mul, hM]

/-- The finite Born distribution of the fair forward/backward interference experiment. -/
def currentRecordLaw (ψ : UnitSpinorField S) (e : S ≃ S) : FinDist (S × Bool) :=
  Qatlib.Concepts.SpinorSampling.Model.currentCircuitLaw
    (ψ.re false) (ψ.im false) (ψ.re true) (ψ.im true) ψ.coord_unit e

/-- The finite Born distribution for a Pauli readout of the locally normalized field. -/
def spinRecordLaw (ψ : UnitSpinorField S) (p : Fin 3) : FinDist (S × Bool) :=
  Qatlib.Concepts.SpinorSampling.Model.spinCircuitLaw
    (ψ.re false) (ψ.im false) (ψ.re true) (ψ.im true) ψ.coord_unit p

/-- The mixed interference Born distribution has the central current as its signed site mean. -/
theorem current_record_prob (ψ : UnitSpinorField S) (e : S ≃ S) (r : S × Bool) :
    (currentRecordLaw ψ e).prob r = signedRecordWeight (centralCurrentMean ψ e) r := by
  change Qatlib.Concepts.SpinorSampling.Model.currentBornMass
    (ψ.re false) (ψ.im false) (ψ.re true) (ψ.im true) e r = _
  rw [Qatlib.Concepts.SpinorSampling.Model.current_born_mass _ _ _ _ ψ.coord_unit]
  congr 1
  funext x
  simp [centralCurrentMean, current_eq_coordinates,
    Qatlib.Concepts.SpinorSampling.Model.spinorInnerIm, UnitSpinorField.re, UnitSpinorField.im]

/-- The spin Born distribution has the chosen Pauli coordinate as its signed site mean. -/
theorem spin_record_prob (ψ : UnitSpinorField S) (p : Fin 3) (r : S × Bool) :
    (spinRecordLaw ψ p).prob r = signedRecordWeight (fun x => readoutSpin (ψ.value x) p) r := by
  change Qatlib.Concepts.SpinorSampling.Model.spinBornMass
    (ψ.re false) (ψ.im false) (ψ.re true) (ψ.im true) p r = _
  rw [Qatlib.Concepts.SpinorSampling.Model.spin_born_mass _ _ _ _ ψ.coord_unit]
  simp only [readout_spin_eq_pauli]

/-- The local density matrix of a spinor in the computational basis. -/
def spinDensity (z : Spinor) : Matrix Bool Bool ℂ :=
  Matrix.vecMulVec (fun b => z b) (star (fun b => z b))

/-- A spinor outer product has trace norm equal to the product of the Euclidean norms. -/
private theorem trace_norm_spinor_outer (z w : Spinor) :
    (Matrix.vecMulVec (fun b => z b) (star (fun b => w b))).traceNorm = ‖z‖ * ‖w‖ := by
  rw [Qatlib.Concepts.MixedFidelity.FidelityMetric.traceNorm_rankOne_eq]
  simp only [Complex.normSq_eq_norm_sq, ← EuclideanSpace.norm_sq_eq]
  rw [← mul_pow, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]

/-- Changing a local spinor changes its density in trace norm by at most the Euclidean
distance times the sum of the two spinor norms. -/
theorem trace_norm_spin_density_sub_le (z w : Spinor) :
    (spinDensity z - spinDensity w).traceNorm ≤ (‖z‖ + ‖w‖) * ‖z - w‖ := by
  let A := Matrix.vecMulVec (fun b => (z - w) b) (star (fun b => z b))
  let B := Matrix.vecMulVec (fun b => w b) (star (fun b => (z - w) b))
  have h : spinDensity z - spinDensity w = A + B := by
    ext i j
    simp [spinDensity, A, B, Matrix.vecMulVec, Pi.star_apply, star_sub]
    ring
  rw [h]
  calc
    (A + B).traceNorm ≤ A.traceNorm + B.traceNorm := Matrix.traceNorm_add_le _ _
    _ = (‖z‖ + ‖w‖) * ‖z - w‖ := by
      dsimp only [A, B]
      rw [trace_norm_spinor_outer, trace_norm_spinor_outer]
      ring

/-- The factor `2` transports an operator-norm error between two local isometric
preparations to a trace-norm error, uniformly over all input unit spinors. -/
theorem trace_norm_preparation_error (U V : Spinor →ₗᵢ[ℂ] Spinor) (z : Spinor) (hz : ‖z‖ = 1) :
    (spinDensity (U z) - spinDensity (V z)).traceNorm ≤
      2 * ‖U.toContinuousLinearMap - V.toContinuousLinearMap‖ := by
  have h := (U.toContinuousLinearMap - V.toContinuousLinearMap).le_opNorm z
  rw [hz, mul_one] at h
  change ‖U z - V z‖ ≤ ‖U.toContinuousLinearMap - V.toContinuousLinearMap‖ at h
  have hρ := trace_norm_spin_density_sub_le (U z) (V z)
  rw [U.norm_map, V.norm_map, hz] at hρ
  linarith

end
end Qatlib.Concepts.SpinorSampling.Model
