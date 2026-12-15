/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GaussSumEst02.MainResults.Claims.ChiStatePreparation
public import Qatlib.Papers.GaussSumEst02.MainResults.Source.PhaseSampling
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit

@[expose] public section

/-!
# Controlled finite-field Gauss phase readout

Algorithm 1 and Theorem 1 of [VanDamSeroussi2002] leave an inactive component
unchanged and apply the Fourier and character operations to the character state.
On this two-dimensional subspace, running the controlled operations (k) times
produces (k) times the relative phase. The projection in Fact 2 yields its exact
Bernoulli probability. The cost counts controlled Fourier and character macros.

[Fixed source, pp. 3–5](https://arxiv.org/pdf/quant-ph/0207131v1#page=3).
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped ComplexConjugate
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.GaussSumEst02.MainResults.Source
open Qatlib.Papers.GaussSumEst02.MainResults.Claims

namespace Qatlib.Papers.GaussSumEst02.MainResults

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The normalized finite-field Fourier kernel of Algorithm 1. -/
def gaussFourier (e : Qatlib.Papers.GaussSumEst02.MainResults.Source.AddChar K) (β : K) :
    Matrix K K ℂ :=
  Matrix.of fun y x => (Real.sqrt (Fintype.card K) : ℂ)⁻¹ * e.toFun (β * y * x)

/-- The known character correction. The zero-frequency basis state is left fixed. -/
def gaussCorrection (χ : MultChar K) : Matrix K K ℂ :=
  Matrix.diagonal fun y => if y = 0 then 1 else χ.toFun y ^ 2

/-- Nontrivial additive-character orthogonality gives a unitary Fourier kernel. -/
theorem gauss_fourier_unitary (e : Qatlib.Papers.GaussSumEst02.MainResults.Source.AddChar K)
    {β : K} (hβ : β ≠ 0) : gaussFourier e β ∈ Matrix.unitaryGroup K ℂ := by
  classical
  apply Matrix.mem_unitaryGroup_iff'.2
  rw [Matrix.star_eq_conjTranspose]
  ext x y
  have hscale : (Real.sqrt (Fintype.card K) : ℂ)⁻¹ *
      (Real.sqrt (Fintype.card K) : ℂ)⁻¹ = (Fintype.card K : ℂ)⁻¹ := by
    rw [← pow_two, inv_pow]
    congr 1
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (Fintype.card K) : (0 : ℝ) ≤ Fintype.card K)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, gaussFourier, Matrix.of_apply,
    RCLike.star_def, map_mul, map_inv₀, Complex.conj_ofReal]
  have hterm (i : K) :
      ((Real.sqrt (Fintype.card K) : ℂ)⁻¹ * conj (e.toFun (β * i * x))) *
        ((Real.sqrt (Fintype.card K) : ℂ)⁻¹ * e.toFun (β * i * y)) =
      (Fintype.card K : ℂ)⁻¹ * e.toFun ((β * (y - x)) * i) := by
    rw [show ((β * (y - x)) * i) = -(β * i * x) + β * i * y by ring,
      e.map_add', ← e.conj_apply, ← hscale]
    ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum]
  by_cases hxy : x = y
  · subst y
    have hcard : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [e.map_zero', hcard]
  · have hc : β * (y - x) ≠ 0 := mul_ne_zero hβ (sub_ne_zero.mpr fun h => hxy h.symm)
    rw [e.sum_mul_eq_zero hc]
    simp [hxy]

/-- The correction is a diagonal unitary, including at zero frequency. -/
theorem gauss_correction_unitary (χ : MultChar K) :
    gaussCorrection χ ∈ Matrix.unitaryGroup K ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.2
  rw [Matrix.star_eq_conjTranspose, gaussCorrection, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext y
  change conj (if y = 0 then 1 else χ.toFun y ^ 2) *
    (if y = 0 then 1 else χ.toFun y ^ 2) = 1
  by_cases h : y = 0
  · simp [h]
  · simp only [h, ite_false]
    have hnorm : ‖χ.toFun y ^ 2‖ = 1 := by simp [norm_pow, χ.norm_eq_one y h]
    rw [MultChar.conj_eq_inv_of_norm_one hnorm]
    exact inv_mul_cancel₀ (pow_ne_zero _ (χ.toFun_ne_zero h))

/-- Add a one-dimensional inactive branch to a matrix. -/
def inactiveLift (U : Matrix K K ℂ) : Matrix (Option K) (Option K) ℂ :=
  Matrix.of fun a b => match a, b with
    | none, none => 1
    | some y, some x => U y x
    | _, _ => 0

/-- A vector with one inactive amplitude and an active field vector. -/
def inactiveVector (idle : ℂ) (ψ : QState K) : QState (Option K)
  | none => idle
  | some x => ψ x

omit [Field K] [DecidableEq K] in
/-- A lifted gate leaves the inactive component fixed and applies the gate on the field. -/
theorem apply_inactive_lift (U : Matrix K K ℂ) (idle : ℂ) (ψ : QState K) :
    ApplyGate (inactiveLift U) (inactiveVector idle ψ) =
      inactiveVector idle (ApplyGate U ψ) := by
  funext x
  cases x <;> simp [ApplyGate, Matrix.mulVec, dotProduct, Fintype.sum_option,
    inactiveLift, inactiveVector]

/-- The Gauss operation is the given Fourier transform followed by the known
nonzero-frequency correction. The zero amplitude vanishes for a nontrivial character. -/
theorem apply_gauss_field_gates (χ : MultChar K)
    (e : Qatlib.Papers.GaussSumEst02.MainResults.Source.AddChar K)
    (hnt : χ.IsNontrivial) {β : K} (hβ : β ≠ 0) :
    ApplyGate (gaussCorrection χ) (ApplyGate (gaussFourier e β) (chiState χ)) =
      (gaussSum χ.toFun e β / (Real.sqrt (Fintype.card K) : ℂ)) • chiState χ := by
  have hF : ApplyGate (gaussFourier e β) (chiState χ) = fourierChi χ e β := by
    funext y
    unfold ApplyGate gaussFourier fourierChi
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hF, gaussCorrection, applyGate_diagonal]
  have hsource := algorithm1_phase_change χ e hnt hβ
  funext y
  have hy := congrFun hsource y
  by_cases hz : y = 0
  · subst y
    have hzF : fourierChi χ e β 0 = 0 := by
      unfold fourierChi chiState
      simp only [mul_zero, zero_mul, e.map_zero', mul_one, div_eq_mul_inv,
        ← Finset.sum_mul, multChar_sum_eq_zero χ hnt]
    simp [hzF, chiState, χ.map_zero']
  · simpa [hz] using hy

/-- One controlled Gauss call consists of the two lifted source gates. -/
def controlledGaussWord (χ : MultChar K)
    (e : Qatlib.Papers.GaussSumEst02.MainResults.Source.AddChar K) (β : K) :
    Circuit (Option K) :=
  [Step.gate (inactiveLift (gaussFourier e β)), Step.gate (inactiveLift (gaussCorrection χ))]

/-- Concatenate the actual controlled pair once for each coherent repeat. -/
def repeatedGaussWord (χ : MultChar K)
    (e : Qatlib.Papers.GaussSumEst02.MainResults.Source.AddChar K) (β : K) (k : ℕ) :
    Circuit (Option K) :=
  (List.replicate k (controlledGaussWord χ e β)).flatten

/-- The two-gate word raises the Gauss eigenvalue to the number of coherent repeats. -/
theorem run_repeated_gauss_word (χ : MultChar K)
    (e : Qatlib.Papers.GaussSumEst02.MainResults.Source.AddChar K)
    (hnt : χ.IsNontrivial) {β : K} (hβ : β ≠ 0) (k : ℕ) (idle active : ℂ) :
    Run 1 (repeatedGaussWord χ e β k) (inactiveVector idle (active • chiState χ)) =
      inactiveVector idle
        ((active * (gaussSum χ.toFun e β / (Real.sqrt (Fintype.card K) : ℂ)) ^ k) • chiState χ) := by
  induction k generalizing active with
  | zero => simp [repeatedGaussWord]
  | succ k ih =>
    rw [repeatedGaussWord, List.replicate_succ, List.flatten_cons, run_append]
    change Run 1 (repeatedGaussWord χ e β k)
      (Run 1 (controlledGaussWord χ e β)
        (inactiveVector idle (active • chiState χ))) = _
    have hstep : Run 1 (controlledGaussWord χ e β)
        (inactiveVector idle (active • chiState χ)) =
        inactiveVector idle
          ((active * (gaussSum χ.toFun e β / (Real.sqrt (Fintype.card K) : ℂ))) • chiState χ) := by
      simp only [controlledGaussWord, run_gate, run_nil, apply_inactive_lift]
      change inactiveVector idle
        ((gaussCorrection χ).mulVec ((gaussFourier e β).mulVec (active • chiState χ))) = _
      simp only [Matrix.mulVec_smul]
      change inactiveVector idle
        (active • ApplyGate (gaussCorrection χ) (ApplyGate (gaussFourier e β) (chiState χ))) = _
      rw [apply_gauss_field_gates χ e hnt hβ, ← mul_smul]
    rw [hstep, ih]
    simp only [pow_succ]
    congr 2
    ring

/-- The gate ledger is exact for the repeated two-macro word. -/
theorem repeated_gauss_gate_count (χ : MultChar K)
    (e : Qatlib.Papers.GaussSumEst02.MainResults.Source.AddChar K) (β : K) (k : ℕ) :
    GateCount (repeatedGaussWord χ e β k) = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [repeatedGaussWord, List.replicate_succ, List.flatten_cons, gateCount_append]
      change 2 + GateCount (repeatedGaussWord χ e β k) = _
      omega

/-- The phase-reference state is the normalized equal superposition of the inactive
component and the phase-weighted character state. -/
def phaseReference (χ : MultChar K) (z : ℂ) : QState (Option K) :=
  inactiveVector (Real.sqrt 2 : ℂ)⁻¹
    (((Real.sqrt 2 : ℂ)⁻¹ * z) • chiState χ)

/-- Born probability for the projection onto the one-dimensional reference state. -/
def phaseProjectionProb (reference output : QState (Option K)) : ℝ :=
  ‖∑ x : Option K, conj (reference x) * output x‖ ^ 2

omit [DecidableEq K] in
/-- The two-dimensional overlap is the sum of its inactive and character components. -/
theorem phase_reference_overlap (χ : MultChar K) (hnt : χ.IsNontrivial) (z w : ℂ) :
    (∑ x : Option K, conj (phaseReference χ z x) * phaseReference χ w x) =
      (1 + conj z * w) / 2 := by
  have hχ : (∑ x : K, ‖chiState χ x‖ ^ 2) = 1 :=
    (lemma1_chiStatePreparation χ hnt _ _ (polyLog_const 1 Nat.one_pos)
      (polyLog_const 1 Nat.one_pos)).1
  have hsqrt : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hscale : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← pow_two, inv_pow, hsqrt]
  have hinner : (∑ x : K, conj (chiState χ x) * chiState χ x) = 1 := by
    simp_rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    exact_mod_cast hχ
  rw [Fintype.sum_option]
  simp only [phaseReference, inactiveVector, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀,
    Complex.conj_ofReal]
  have hsum : (∑ x : K, (((Real.sqrt 2 : ℂ)⁻¹ * conj z) * conj (chiState χ x)) *
      ((Real.sqrt 2 : ℂ)⁻¹ * w * chiState χ x)) =
      (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * (conj z * w) := by
    rw [← mul_one (_ * _ * _), ← hinner, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hsum, hscale]
  ring

omit [DecidableEq K] in
/-- A unit phase produces a normalized state for the measurement axis. -/
theorem normalized_phase_reference (χ : MultChar K) (hnt : χ.IsNontrivial)
    {z : ℂ} (hz : ‖z‖ = 1) : Normalized (phaseReference χ z) := by
  have hphase := phase_reference_overlap χ hnt z z
  have hz' : conj z * z = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
    norm_num
  rw [hz'] at hphase
  norm_num at hphase
  simp_rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq] at hphase
  unfold Normalized
  rw [Fintype.sum_option]
  exact_mod_cast hphase

/-- Fact 2 for (k) coherent calls to the finite-field Gauss operation, with the
explicit underlying macro count. The phase is periodic throughout. -/
theorem controlled_gauss_phase_readout (χ : MultChar K)
    (e : Qatlib.Papers.GaussSumEst02.MainResults.Source.AddChar K)
    (hnt : χ.IsNontrivial) {β : K} (hβ : β ≠ 0) (γ φ : ℝ)
    (hγ : gaussSum χ.toFun e β / (Real.sqrt (Fintype.card K) : ℂ) =
      Complex.exp (γ * Complex.I)) (k : ℕ) :
    phaseProjectionProb (phaseReference χ (Complex.exp (φ * Complex.I)))
        (Run 1 (repeatedGaussWord χ e β k) (phaseReference χ 1)) =
      bornPlus ((k : ℝ) * γ) φ ∧
    GateCount (repeatedGaussWord χ e β k) = 2 * k := by
  refine ⟨?_, repeated_gauss_gate_count χ e β k⟩
  have hrun : Run 1 (repeatedGaussWord χ e β k) (phaseReference χ 1) =
      phaseReference χ (Complex.exp (((k : ℝ) * γ) * Complex.I)) := by
    rw [phaseReference, run_repeated_gauss_word χ e hnt hβ, hγ]
    rw [← Complex.exp_nat_mul]
    push_cast
    simp [phaseReference, mul_assoc]
  rw [hrun, phaseProjectionProb, phase_reference_overlap χ hnt]
  have hphase : conj (Complex.exp (φ * Complex.I)) *
      Complex.exp (((k : ℝ) * γ) * Complex.I) =
      Complex.exp ((((k : ℝ) * γ) - φ) * Complex.I) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [hphase]
  let θ : ℝ := (k : ℝ) * γ - φ
  have hθ : ((k : ℂ) * γ - φ) = (θ : ℂ) := by
    simp [θ]
  push_cast
  rw [hθ]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_div, Complex.normSq_add,
    Complex.normSq_one, Complex.normSq_ofNat, bornPlus]
  simp only [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow,
    one_mul, Complex.conj_re, Complex.exp_ofReal_mul_I_re]
  change (1 + 1 + 2 * Real.cos θ) / _ = (1 + Real.cos θ) / 2
  norm_num
  ring

end Qatlib.Papers.GaussSumEst02.MainResults
