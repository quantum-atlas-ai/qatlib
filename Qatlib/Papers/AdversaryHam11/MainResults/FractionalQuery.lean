/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversaryHam11.MainResults.HamiltonianOracleModel
public import Qatlib.Concepts.Query.Conversion.GramQueryCore.ModelSemantics.VolterraAndOracleLogSemanticsQuan
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A norm-bounded continuous implementation of a fractional phase query

[YongeMallo2011], §2, gives a diagonal evolution for a fractional phase query.
Using the bit itself as the eigenvalue meets the unit norm bound. Evolving for π/M
then implements the displayed fraction of a query on every input amplitude.
[Fixed preprint](https://arxiv.org/abs/1108.2479v1).
-/

@[expose] public section

set_option autoImplicit false

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AdversaryHam11.MainResults

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The diagonal projection with eigenvalue one at marked addresses. -/
noncomputable def bitGenerator (f : I → Bool) : Matrix I I ℂ :=
  Matrix.diagonal fun j => if f j then 1 else 0

/-- The address generator satisfies the source normalization on any finite address space. -/
theorem bitGenerator_norm_le (f : I → Bool) : ‖bitGenerator f‖ ≤ 1 := by
  rw [bitGenerator, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  cases f j <;> simp

/-- The unit-time generator π printed in §2 exceeds the local norm cap already on a
single marked address. -/
theorem printed_generator_exceeds_cap :
    1 < ‖(Matrix.diagonal (fun _ : Unit => (Real.pi : ℂ)))‖ := by
  rw [Matrix.l2_opNorm_diagonal]
  rw [pi_norm_const, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  linarith [Real.pi_gt_three]

/-- The diagonal phase flow from an arbitrary vector with a fixed input bit at each address. -/
noncomputable def bitPhaseFlow (f : I → Bool) (ψ : QState I) (t : ℝ) : QState I :=
  fun j => (if f j then Complex.exp (-Complex.I * (t : ℂ)) else 1) * ψ j

omit [Fintype I] [DecidableEq I] in

/-- The phase flow starts at the given vector. -/
theorem bitPhaseFlow_zero (f : I → Bool) (ψ : QState I) : bitPhaseFlow f ψ 0 = ψ := by
  funext j
  simp [bitPhaseFlow]

/-- The phase flow solves the Schrödinger equation for the norm-bounded generator and
zero driver on every real time. -/
theorem bitPhaseFlow_derivative (f : I → Bool) (ψ : QState I) (t : ℝ) :
    HasDerivAt (bitPhaseFlow f ψ)
      ((-Complex.I) • (bitGenerator f).mulVec (bitPhaseFlow f ψ t)) t := by
  apply hasDerivAt_pi.mpr
  intro j
  have hreal : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using!
      (Complex.ofRealCLM.hasDerivAt (x := t))
  cases hj : f j
  · simp [bitPhaseFlow, bitGenerator, Matrix.mulVec_diagonal, hj, hasDerivAt_const]
  · simpa [bitPhaseFlow, bitGenerator, Matrix.mulVec_diagonal, hj, mul_assoc, mul_left_comm,
      mul_comm] using (((hreal.const_mul (-Complex.I)).cexp).mul_const (ψ j))

omit [Fintype I] [DecidableEq I] in

/-- At the corrected physical duration π/M the marked amplitudes acquire phase
exp(−iπ/M), while all other amplitudes keep their value. -/
theorem bitPhaseFlow_fraction (f : I → Bool) (ψ : QState I) (m : ℕ) :
    bitPhaseFlow f ψ (Real.pi / m) =
      fun j => (if f j then Complex.exp (-(Complex.I * Real.pi) / m) else 1) * ψ j := by
  funext j
  simp [bitPhaseFlow, div_eq_mul_inv, mul_assoc]

/-- For a workspace-extended input bit string, the bit generator is the sum of its
orthogonal address blocks. Each block is supported only on the corresponding address. -/
theorem bitGenerator_address_blocks {n : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (x : Fin n → Bool) :
    let block := fun j : Fin n => bitGenerator (fun p : Fin n × W => decide (p.1 = j) && x j)
    (∑ j, block j) = bitGenerator (fun p : Fin n × W => x p.1) ∧
      (∀ j, ‖block j‖ ≤ 1) ∧ (∀ j k, j ≠ k → block j * block k = 0) := by
  dsimp only
  refine ⟨?_, fun _ => bitGenerator_norm_le _, ?_⟩
  · ext p q
    rw [Matrix.sum_apply, Finset.sum_eq_single p.1]
    · simp [bitGenerator, Matrix.diagonal_apply]
    · intro j _ hj
      simp [bitGenerator, Matrix.diagonal_apply, Ne.symm hj]
    · simp
  · intro j k hne
    rw [bitGenerator, bitGenerator, Matrix.diagonal_mul_diagonal]
    ext p q
    by_cases hj : p.1 = j
    · simp [Matrix.diagonal_apply, hj, hne]
    · simp [Matrix.diagonal_apply, hj]

open Qatlib.Concepts.GramQueryCore.LowerBoundTools Qatlib.Concepts.GramQueryCore.ModelSemantics
open Qatlib.Foundations.QueryWordCore.Circuit

/-- The input-independent driver can realize any unitary in any positive duration:
rescale the Hermitian logarithm by the reciprocal duration. -/
theorem driver_scaled_log (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    {d : ℝ} (hd : 0 < d) :
    ((d : ℂ)⁻¹ • sourceLog U).IsHermitian ∧
      sourceVolterraMatrix (fun _ => (d : ℂ)⁻¹ • sourceLog U) d = U := by
  obtain ⟨V, θ, hV, _, hrep, hlog⟩ := sourceLog_representation I U hU
  let scaled := fun j : I => θ j / d
  have hdiag : Matrix.diagonal (fun j => (scaled j : ℂ)) =
      (d : ℂ)⁻¹ • Matrix.diagonal (fun j => (θ j : ℂ)) := by
    rw [← Matrix.diagonal_smul]
    apply congrArg Matrix.diagonal
    funext j
    simp [scaled, div_eq_mul_inv, mul_comm]
  have hs : (d : ℂ)⁻¹ • sourceLog U =
      V * Matrix.diagonal (fun j => (scaled j : ℂ)) * Vᴴ := by
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, hlog]
  constructor
  · exact (sourceLog_hermitian_norm I U hU).1.smul (by simp [IsSelfAdjoint])
  · let K : ℝ → Matrix I I ℂ := fun _ => V * Matrix.diagonal (fun j => (scaled j : ℂ)) * Vᴴ
    let F : ℝ → Matrix I I ℂ := fun t =>
      V * Matrix.diagonal (fun j => Complex.exp (-Complex.I * t * scaled j)) * Vᴴ
    have hF : sourceVolterra K d F := sourceVolterra_const_spectral V scaled hV d hd.le
    have hv := sourceVolterraMatrix_eq K d hd.le (fun _ _ => continuous_const.intervalIntegrable 0 d)
      F hF
    rw [hs]
    change sourceVolterraMatrix K d = U
    rw [hv, hrep]
    have he (j : I) : -Complex.I * (d : ℂ) * (scaled j : ℂ) = -Complex.I * θ j := by
      dsimp [scaled]
      push_cast
      field_simp [show (d : ℂ) ≠ 0 by exact_mod_cast hd.ne']
    simp only [F, he]

/-- Execute a fractional-query word using a chosen positive driver duration per
explicit gate and π/M units of bit-generator time per query. The accumulated time is
returned together with the state. -/
noncomputable def pulseRun (f : I → Bool) (m : ℕ) (d : ℝ) : Circuit I → QState I → QState I × ℝ
  | [], ψ => (ψ, 0)
  | .gate U :: c, ψ =>
    let out := pulseRun f m d c (ApplyGate (sourceVolterraMatrix (fun _ => (d : ℂ)⁻¹ • sourceLog U) d) ψ)
    (out.1, d + out.2)
  | .query :: c, ψ =>
    let out := pulseRun f m d c (bitPhaseFlow f ψ (Real.pi / m))
    (out.1, Real.pi / m + out.2)

/-- For arbitrary finite interleavings of input-independent unitaries and fractional
queries, the pulse sequence has exactly the source word's action on every state. Its
elapsed time charges each driver gate its prescribed positive duration. -/
theorem pulseRun_action_and_time (f : I → Bool) (m : ℕ) {d : ℝ} (hd : 0 < d) (c : Circuit I)
    (hc : IsUnitaryCircuit c) (ψ : QState I) :
    pulseRun f m d c ψ =
      (Run (Matrix.diagonal fun i => if f i then Complex.exp (-(Complex.I * Real.pi) / m)
        else 1) c ψ, (GateCount c : ℝ) * d + (QueryCount c : ℝ) * (Real.pi / m)) := by
  induction c generalizing ψ with
  | nil => simp [pulseRun, Run]
  | cons step c ih =>
    cases step with
    | gate U =>
      obtain ⟨hu, htail⟩ := (isUnitaryCircuit_gate U c).mp hc
      simp only [pulseRun, (driver_scaled_log U hu hd).2, ih htail, Run,
        gateCount_gate, queryCount_gate, Nat.cast_add, Nat.cast_one, Prod.mk.injEq, true_and]
      ring
    | query =>
      have htail := (isUnitaryCircuit_query c).mp hc
      simp only [pulseRun, ih htail, Run, gateCount_query, queryCount_query, Nat.cast_add,
        Nat.cast_one, Prod.mk.injEq, bitPhaseFlow_fraction, ApplyGate]
      constructor
      · congr 1
        funext i
        rw [Matrix.mulVec_diagonal]
      · ring

end Qatlib.Papers.AdversaryHam11.MainResults
