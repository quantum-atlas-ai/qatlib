/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Qatlib.Concepts.Algebraic.Arithmetic.FiniteFieldAlgo.GaussSums.TraceFourierEigenphase
public import Qatlib.Concepts.Dynamics.Evolution.LchsSimulation.StaticLchs.ReadoutError
public import Qatlib.Concepts.Linear.Spectrum.SpectralReadout.OffGridPhaseReadout
import Mathlib.Tactic.Abel

/-!
# Controlled readout of finite-field Gauss phases

The normalized Gauss sum is read by a counted phase-estimation circuit with a clean
flag. Its phase register measures the circular phase in turns, with a uniform
success bound in a window of radius `1/M`. Unitary controlled-access errors are
charged in the Euclidean operator norm.

The arithmetic ledger prices state preparation, the controlled field QFT and
compute–phase–uncompute for the character phase separately. The fees are inputs
of the access model. The model leaves discrete-log and Fourier gate synthesis to
the implementation supplying those operations.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.LchsSimulation.StaticLchs

namespace Qatlib.Concepts.FiniteFieldAlgo.GaussSums

variable {K : Type} [Field K] [Fintype K]

/-- The principal argument of the normalized Gauss sum expressed in turns. -/
def gaussPhase (χ : MulChar K ℂ) (ψ : AddChar K ℂ) (β : K) : ℝ :=
  (gaussEigenvalue χ ψ β).arg / (2 * Real.pi)

/-- The phase in turns parametrizes the exact Gauss eigenvalue on the unit circle. -/
theorem exp_gauss_phase (χ : MulChar K ℂ) (hχ : χ ≠ 1) {ψ : AddChar K ℂ}
    (hψ : ψ.IsPrimitive) {β : K} (hβ : β ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I * (gaussPhase χ ψ β : ℂ)) =
      gaussEigenvalue χ ψ β := by
  have h := Complex.norm_mul_exp_arg_mul_I (gaussEigenvalue χ ψ β)
  rw [gauss_eigenvalue_norm χ hχ hψ hβ, Complex.ofReal_one, one_mul] at h
  calc
    _ = Complex.exp ((gaussEigenvalue χ ψ β).arg * Complex.I) := by
      congr 1
      push_cast [gaussPhase]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp
    _ = _ := h

variable [DecidableEq K]

/-- A full phase-register query with the control on the circuit's flag. -/
def gaussControlledQuery (M : ℕ) (U : Matrix K K ℂ) :
    Matrix (Fin M × (Bool × K)) (Fin M × (Bool × K)) ℂ :=
  TensorGate (1 : Matrix (Fin M) (Fin M) ℂ) (controlOracle U)

/-- Controlled field Fourier and controlled character diagonal gates compose, with
the false flag acting as identity in each factor. -/
theorem gauss_controlled_query_factors (M : ℕ) (χ : MulChar K ℂ)
    (ψ : AddChar K ℂ) (β : K) :
    gaussControlledQuery M (gaussPhaseGate χ ψ β) =
      gaussControlledQuery M (characterDiagonal χ) * gaussControlledQuery M (fieldFourier ψ β) := by
  rw [gaussControlledQuery, gaussPhaseGate, ← controlOracle_mul]
  simp only [gaussControlledQuery, tensorGate_mul, Matrix.one_mul]

/-- Errors of the two supplied controlled unitaries add in the Euclidean operator norm.
The estimate applies to their product on the entire phase, flag and field register. -/
theorem gauss_controlled_query_error (M : ℕ) (χ : MulChar K ℂ)
    {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) {β : K} (hβ : β ≠ 0)
    (D F : Matrix (Fin M × (Bool × K)) (Fin M × (Bool × K)) ℂ)
    (hD : D ∈ Matrix.unitaryGroup (Fin M × (Bool × K)) ℂ) :
    ‖D * F - gaussControlledQuery M (gaussPhaseGate χ ψ β)‖ ≤
      ‖D - gaussControlledQuery M (characterDiagonal χ)‖ +
        ‖F - gaussControlledQuery M (fieldFourier ψ β)‖ := by
  rw [gauss_controlled_query_factors]
  let D₀ := gaussControlledQuery M (characterDiagonal χ)
  let F₀ := gaussControlledQuery M (fieldFourier ψ β)
  have hF₀ : F₀ ∈ Matrix.unitaryGroup (Fin M × (Bool × K)) ℂ :=
    tensorGate_unitary (by simp) (controlOracle_unitary (field_fourier_unitary hψ hβ))
  calc
    ‖D * F - D₀ * F₀‖ = ‖D * (F - F₀) + (D - D₀) * F₀‖ := by
      rw [mul_sub, sub_mul]
      abel_nf
    _ ≤ ‖D * (F - F₀)‖ + ‖(D - D₀) * F₀‖ := norm_add_le _ _
    _ = ‖D - D₀‖ + ‖F - F₀‖ := by
      rw [CStarRing.norm_mem_unitary_mul _ hD, CStarRing.norm_mul_mem_unitary _ hF₀, add_comm]

/-- Initialize the phase label and the control flag to zero and prepare the character ket. -/
def gaussQPEInput (M : ℕ) (hM : 0 < M) (χ : MulChar K ℂ) :
    QState (Fin M × (Bool × K)) :=
  TensorState (Ket (⟨0, hM⟩ : Fin M)) (TensorState (Ket false) (characterKet χ))

/-- The measured labels within one grid spacing of the true phase, modulo one turn.
The flag and the field output are both marginalized. -/
def gaussPhaseWindow (K : Type) [Fintype K] (M : ℕ) (φ : ℝ) :
    Finset (Fin M × (Bool × K)) := by
  classical
  exact Finset.univ.filter (fun p => phaseDistance φ ((p.1.val : ℝ) / M) ≤ 1 / (M : ℝ))

/-- The exact circuit readout has the off-grid kernel law on the Gauss eigenstate.
The flag returns to false, and there are exactly `M - 1` controlled queries. -/
theorem gauss_qpe_output (M : ℕ) (hM : 0 < M) (χ : MulChar K ℂ) (hχ : χ ≠ 1)
    {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) {β : K} (hβ : β ≠ 0) :
    Run (gaussControlledQuery M (gaussPhaseGate χ ψ β)) (countedPhaseCircuit M)
      (gaussQPEInput M hM χ) =
      (fun p => if p.2.1 then 0 else qpeKernel M (gaussPhase χ ψ β) p.1 * characterKet χ p.2.2) ∧
    QueryCount (countedPhaseCircuit (I := K) M) = M - 1 := by
  have hc := counted_offgrid_qpe_clean_flag M hM (gaussPhaseGate χ ψ β) (characterKet χ)
  refine ⟨hc.1.trans ?_, hc.2.1⟩
  rw [qpeOutput_eigen M _ _ (gaussPhase χ ψ β)]
  · rfl
  · rw [exp_gauss_phase χ hχ hψ hβ]
    exact gauss_phase_gate_eigen χ hχ ψ β

/-- A unitary approximation to the controlled query with operator error at most `δ`
gives circular error at most `1/M` with probability at least
`8/π² - 2*(M-1)*δ`. The bound is uniform in the field, its characters and their phase. -/
theorem gauss_qpe_phase_window (M : ℕ) (hM : 2 ≤ M) (χ : MulChar K ℂ) (hχ : χ ≠ 1)
    {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) {β : K} (hβ : β ≠ 0)
    (V : Matrix (Fin M × (Bool × K)) (Fin M × (Bool × K)) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin M × (Bool × K)) ℂ) (δ : ℝ)
    (hδ : ‖V - gaussControlledQuery M (gaussPhaseGate χ ψ β)‖ ≤ δ) :
    8 / Real.pi ^ 2 - 2 * ((M - 1 : ℕ) : ℝ) * δ ≤
      MeasureProb (Run V (countedPhaseCircuit M) (gaussQPEInput M (by omega) χ))
        (gaussPhaseWindow K M (gaussPhase χ ψ β)) := by
  classical
  have hpos : 0 < M := by omega
  let U := gaussPhaseGate χ ψ β
  let P := gaussControlledQuery M U
  let E := gaussPhaseWindow K M (gaussPhase χ ψ β)
  have hP : P ∈ Matrix.unitaryGroup (Fin M × (Bool × K)) ℂ :=
    tensorGate_unitary (by simp) (controlOracle_unitary (gauss_phase_gate_unitary χ hψ hβ))
  have hk := (normalized_iff_norm_toEuclidean_fromVec _).mpr (character_ket_unit χ)
  have hin : Normalized (gaussQPEInput M hpos χ) :=
    normalized_tensorState (normalized_ket _) (normalized_tensorState (normalized_ket _) hk)
  have hc := counted_offgrid_qpe_clean_flag M hpos U (characterKet χ)
  have hb := measureProb_run_sub_le_queryCount_of_le V P (countedPhaseCircuit M)
    (gaussQPEInput M hpos χ) E δ hV hP hc.2.2.2 hin hδ
  rw [hc.2.1] at hb
  have hi : 8 / Real.pi ^ 2 ≤
      MeasureProb (Run P (countedPhaseCircuit M) (gaussQPEInput M hpos χ)) E := by
    change _ ≤ MeasureProb (Run (gaussControlledQuery M U) _ _) _
    rw [(gauss_qpe_output M hpos χ hχ hψ hβ).1]
    simp only [E, gaussPhaseWindow, MeasureProb, BornProb, Finset.sum_filter]
    rw [Fintype.sum_prod_type]
    have hm (z : Fin M) :
        (∑ b : Bool × K, ‖(if b.1 then 0 else
            qpeKernel M (gaussPhase χ ψ β) z * characterKet χ b.2)‖ ^ 2) =
          ‖qpeKernel M (gaussPhase χ ψ β) z‖ ^ 2 := by
      have hnorm : (∑ x : K, ‖characterKet χ x‖ ^ 2) = 1 := hk
      rw [Fintype.sum_prod_type]
      simp [mul_pow, ← Finset.mul_sum, hnorm]
    have he (z : Fin M) (a : Prop) [Decidable a] :
        (∑ b : Bool × K, if a then
          ‖(if b.1 then 0 else qpeKernel M (gaussPhase χ ψ β) z * characterKet χ b.2)‖ ^ 2
          else 0) = if a then ‖qpeKernel M (gaussPhase χ ψ β) z‖ ^ 2 else 0 := by
      by_cases ha : a <;> simp [ha, hm]
    simp_rw [he]
    simpa only [Finset.sum_filter] using offgrid_phase_window_probability M (gaussPhase χ ψ β) hM
  have hlo := (abs_le.mp hb).1
  change _ ≤ MeasureProb (Run V (countedPhaseCircuit M) (gaussQPEInput M hpos χ)) E
  linarith only [hlo, hi]

/-- Arithmetic fees for one prepared state and the component operations of controlled readout.
The discrete-log fee covers either direction, with a clean reversible implementation. -/
structure GaussReadoutFees where
  preparation : ℕ
  controlledFieldFourier : ℕ
  discreteLog : ℕ
  controlledCharacterPhase : ℕ
  threshold : ℕ
  readoutFourier : ℕ

/-- Price one preparation, all controlled Fourier and character calls, paired threshold toggles,
and the forward and inverse phase-register Fourier transforms. -/
def gaussReadoutCost (M : ℕ) (fees : GaussReadoutFees) : ℕ :=
  fees.preparation + (M - 1) * (fees.controlledFieldFourier + 2 * fees.discreteLog +
    fees.controlledCharacterPhase + 2 * fees.threshold) + 2 * fees.readoutFourier

/-- The fees match the actual counted circuit schedule when each controlled character query
is implemented by a discrete-log computation, a phase and an inverse computation. -/
theorem gauss_readout_cost_eq_counted (M : ℕ) (hM : 0 < M) (fees : GaussReadoutFees)
    (χ : MulChar K ℂ) (ψ : AddChar K ℂ) (β : K) :
    gaussReadoutCost M fees =
      fees.preparation + QueryCount (countedPhaseCircuit (I := K) M) *
        (fees.controlledFieldFourier + 2 * fees.discreteLog + fees.controlledCharacterPhase +
          2 * fees.threshold) + 2 * fees.readoutFourier := by
  rw [(counted_offgrid_qpe_clean_flag M hM (gaussPhaseGate χ ψ β) (characterKet χ)).2.1]
  rfl

/-- A single uniform bound on component fees gives a uniform linear-in-grid-size arithmetic
bound. The component cap can depend on field size and synthesis precision. -/
theorem gauss_readout_cost_le (M B : ℕ) (fees : GaussReadoutFees)
    (hp : fees.preparation ≤ B) (hf : fees.controlledFieldFourier ≤ B)
    (hd : fees.discreteLog ≤ B) (hc : fees.controlledCharacterPhase ≤ B)
    (ht : fees.threshold ≤ B) (hr : fees.readoutFourier ≤ B) :
    gaussReadoutCost M fees ≤ (3 + 6 * (M - 1)) * B := by
  have hquery : fees.controlledFieldFourier + 2 * fees.discreteLog +
      fees.controlledCharacterPhase + 2 * fees.threshold ≤ 6 * B := by omega
  calc
    gaussReadoutCost M fees ≤ 3 * B + (M - 1) * (6 * B) + 0 := by
      have h := Nat.mul_le_mul_left (M - 1) hquery
      unfold gaussReadoutCost
      omega
    _ = (3 + 6 * (M - 1)) * B := by ring

end Qatlib.Concepts.FiniteFieldAlgo.GaussSums
