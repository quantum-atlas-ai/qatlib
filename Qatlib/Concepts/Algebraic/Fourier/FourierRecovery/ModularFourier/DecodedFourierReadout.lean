/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Algebraic.Fourier.FourierRecovery.ModularFourier.CoherentPowerWord
public import Qatlib.Concepts.Dynamics.Evolution.LchsSimulation.StaticLchs.HybridError
public import Qatlib.Concepts.Information.Channels.ReferenceError.RefTraceError.TensorOperatorNorm
public import Qatlib.Concepts.Linear.Spectrum.SpectralReadout.PhaseReadout.BornPerturbation

@[expose] public section

/-!
# Decoded Born records of local Fourier circuits

The inverse dyadic Fourier word acts on the clock and leaves the finite tag register untouched.
Amplitudes interfere within a tag fibre. Distinct unread tags contribute separate Born weights.
A decoder may reject records, and transport through the decoder has a uniform truncation
bound even for entangled clock and tag inputs. Finite record streams include the empty stream.
-/

set_option autoImplicit false

namespace Qatlib.Concepts.FourierRecovery.ModularFourier

open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Matrix
open scoped Matrix.Norms.L2Operator

/-- Tag an input clock amplitude with the value of the classical function at that clock label. -/
noncomputable def taggedState {n : ℕ} {T : Type*} [DecidableEq T]
    (f : Reg n → T) (c : QState (Reg n)) : QState (Reg n × T) :=
  fun (x,t) => if f x = t then c x else 0

/-- Tagging preserves normalization because each clock amplitude occurs in exactly one tag. -/
theorem tagged_state_normalized {n : ℕ} {T : Type*} [Fintype T] [DecidableEq T]
    (f : Reg n → T) (c : QState (Reg n)) (hc : Normalized c) :
    Normalized (taggedState f c) := by
  classical
  unfold Normalized at hc ⊢
  simpa [Fintype.sum_prod_type, taggedState, apply_ite, ite_pow, eq_comm] using hc

/-- Coherent modular exponentiation of a zero target prepares the tagged clock state, with
the same clean workspace embedding on input and output. -/
theorem power_word_prepares_tagged_state (n w a N : ℕ) (c : QState (Reg n)) :
    let k := (powerGraph n w a N).nodes
    Run 1 (reflectionCompile (powerWord n w a N))
      (booleanDAGEmbed n k w (taggedState (fun _ => fun _ => false) c)) =
      booleanDAGEmbed n k w (taggedState (powerBits n w a N) c) := by
  classical
  dsimp only
  rw [power_word_coherent]
  simp [booleanDAGEmbed, Fintype.sum_prod_type, taggedState, eq_comm]

/-- Apply each individual Fourier gate on the clock, tensored with the identity on the tag. -/
noncomputable def taggedFourierCircuit {n : ℕ} (T : Type*) [DecidableEq T]
    (gs : List (LocalQFTGate n)) : Circuit (Reg n × T) :=
  gs.map fun g => .gate (TensorGate (localGateMatrix g) (1 : Matrix T T ℂ))

/-- The actual inverse Fourier word uses the exact layout and drops rotations past the cutoff. -/
noncomputable def taggedReadoutCircuit (n b : ℕ) (T : Type*) [DecidableEq T] :
    Circuit (Reg n × T) :=
  taggedFourierCircuit T (localProgramAdjoint (approxLocalQFT n b))

/-- Local clock gates compose to the Fourier word matrix tensored with the tag identity. -/
theorem tagged_fourier_run {n : ℕ} {T : Type*} [Fintype T] [DecidableEq T]
    (gs : List (LocalQFTGate n)) (ψ : QState (Reg n × T)) :
    Run 1 (taggedFourierCircuit T gs) ψ =
      ApplyGate (TensorGate (localProgramMatrix gs) (1 : Matrix T T ℂ)) ψ := by
  induction gs generalizing ψ with
  | nil => simp [taggedFourierCircuit, localProgramMatrix, tensorGate_one]
  | cons g gs ih =>
      simp only [taggedFourierCircuit, List.map_cons, Run]
      change Run 1 (taggedFourierCircuit T gs)
        (ApplyGate (TensorGate (localGateMatrix g) (1 : Matrix T T ℂ)) ψ) = _
      rw [ih, ← applyGate_mul, tensorGate_mul, Matrix.one_mul, localProgramMatrix_cons]

/-- A clock-only matrix acts on each tag fibre by matrix-vector multiplication. -/
theorem tagged_gate_apply {n : ℕ} {T : Type*} [Fintype T] [DecidableEq T]
    (A : Matrix (Reg n) (Reg n) ℂ) (ψ : QState (Reg n × T)) (y : Reg n) (t : T) :
    ApplyGate (TensorGate A (1 : Matrix T T ℂ)) ψ (y,t) = ∑ x, A y x * ψ (x,t) := by
  classical
  simp only [ApplyGate, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, tensorGate_apply,
    Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
  simp

/-- The joint Born weight is the squared modulus of the coherent sum on the corresponding
tag fibre. The clock marginal sums these weights over all tags. -/
theorem tagged_fourier_born {n : ℕ} {T : Type*} [Fintype T] [DecidableEq T]
    (gs : List (LocalQFTGate n)) (f : Reg n → T) (c : QState (Reg n)) (y : Reg n) (t : T) :
    BornProb (Run 1 (taggedFourierCircuit T gs) (taggedState f c)) (y,t) =
      ‖∑ x ∈ Finset.univ.filter (fun x => f x = t),
        localProgramMatrix gs y x * c x‖ ^ 2 := by
  rw [tagged_fourier_run, BornProb, tagged_gate_apply, Finset.sum_filter]
  simp [taggedState, mul_ite]

/-- Without truncation the same local circuit gives the inverse DFT kernel on each fibre. -/
theorem exact_tagged_readout_born (n : ℕ) {T : Type*} [Fintype T] [DecidableEq T]
    (f : Reg n → T) (c : QState (Reg n)) (y : Reg n) (t : T) :
    BornProb (Run 1 (taggedFourierCircuit T (localProgramAdjoint (localQFT n)))
      (taggedState f c)) (y,t) =
      ‖∑ x ∈ Finset.univ.filter (fun x => f x = t),
        (relabelGate (bitVecEquiv n).symm (QFTMatrix (2 ^ n)))ᴴ y x * c x‖ ^ 2 := by
  rw [tagged_fourier_born, (localQFT_exact_positive_matrix n).2]

/-- Pull back a finite output event through a possibly rejecting classical decoder. -/
def decodedEvent {I O : Type*} [Fintype I] [DecidableEq O]
    (decode : I → Option O) (event : Finset (Option O)) : Finset I :=
  Finset.univ.filter (fun i => decode i ∈ event)

/-- Decoding transports the exact Born law by summing all records in the specified preimage,
including the rejecting record when the event contains `none`. -/
theorem decoded_event_mass {I O : Type*} [Fintype I] [DecidableEq O]
    (ψ : QState I) (decode : I → Option O) (event : Finset (Option O)) :
    MeasureProb ψ (decodedEvent decode event) =
      ∑ i, if decode i ∈ event then BornProb ψ i else 0 := by
  rw [MeasureProb, decodedEvent, Finset.sum_filter]

/-- Exact decoding after truncated inverse Fourier readout is uniformly within
`π n / 2^b` of decoding the ideal inverse DFT, for every normalized joint input and output event.
The estimate uses the Euclidean operator norm and is independent of the tag dimension. -/
theorem tagged_decoded_truncation (n b : ℕ) {T O : Type*}
    [Fintype T] [DecidableEq T] [DecidableEq O] (decode : Reg n × T → Option O) :
    ∀ (ψ : QState (Reg n × T)), Normalized ψ → ∀ event : Finset (Option O),
      |MeasureProb (Run 1 (taggedReadoutCircuit n b T) ψ) (decodedEvent decode event) -
        MeasureProb (ApplyGate (TensorGate
          (relabelGate (bitVecEquiv n).symm (QFTMatrix (2 ^ n)))ᴴ (1 : Matrix T T ℂ)) ψ)
          (decodedEvent decode event)| ≤ Real.pi * (n : ℝ) / (2 ^ b : ℝ) := by
  intro ψ hψ event
  rw [taggedReadoutCircuit, tagged_fourier_run]
  let A := localProgramMatrix (localProgramAdjoint (approxLocalQFT n b))
  let B := (relabelGate (bitVecEquiv n).symm (QFTMatrix (2 ^ n)))ᴴ
  let I : Matrix T T ℂ := 1
  have hI : I ∈ Matrix.unitaryGroup T ℂ := Submonoid.one_mem _
  have hA : A ∈ Matrix.unitaryGroup (Reg n) ℂ :=
    (localDyadicProgram_run_adjoint_cost n _ (Ket (ZeroStr n))).2.2.2.2.1
  have hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ := by
    dsimp only [B]
    rw [← (localQFT_exact_positive_matrix n).2]
    exact (localDyadicProgram_run_adjoint_cost n _ (Ket (ZeroStr n))).2.2.2.2.1
  have hop : ‖TensorGate A I - TensorGate B I‖ ≤ Real.pi * (n : ℝ) / (2 ^ (b+1) : ℝ) := by
    rw [tensorGate_sub_left, l2_norm_tensorGate]
    calc ‖A - B‖ * ‖I‖ ≤ ‖A - B‖ * 1 :=
          mul_le_mul_of_nonneg_left (l2_norm_unitary_le_one hI) (norm_nonneg _)
      _ = ‖A - B‖ := mul_one _
      _ ≤ _ := (approxLocalQFT_operator_error n b).2
  have hdiff : ApplyGate (TensorGate A I) ψ - ApplyGate (TensorGate B I) ψ =
      ApplyGate (TensorGate A I - TensorGate B I) ψ := by
    funext i
    simp [ApplyGate, Matrix.sub_mulVec]
  have hstate : ‖toEuclidean_fromVec
      (ApplyGate (TensorGate A I) ψ - ApplyGate (TensorGate B I) ψ)‖ ≤
      Real.pi * (n : ℝ) / (2 ^ (b+1) : ℝ) := by
    rw [hdiff]
    refine (norm_applyGate_le _ _).trans ?_
    rw [(normalized_iff_norm_toEuclidean_fromVec ψ).mp hψ, mul_one]
    exact hop
  calc |MeasureProb (ApplyGate (TensorGate A I) ψ) (decodedEvent decode event) -
        MeasureProb (ApplyGate (TensorGate B I) ψ) (decodedEvent decode event)| ≤
        2 * ‖toEuclidean_fromVec
          (ApplyGate (TensorGate A I) ψ - ApplyGate (TensorGate B I) ψ)‖ :=
      measureProb_sub_le_two_mul_l2 _ _ _
        (normalized_applyGate (tensorGate_unitary hA hI) hψ)
        (normalized_applyGate (tensorGate_unitary hB hI) hψ)
    _ ≤ 2 * (Real.pi * (n : ℝ) / (2 ^ (b+1) : ℝ)) :=
      mul_le_mul_of_nonneg_left hstate (by norm_num)
    _ = _ := by rw [pow_succ, div_mul_eq_div_div]; ring

/-- Return the first accepted decoded value, with rejection for an empty or all-rejected stream. -/
def firstDecoded {I O : Type*} (decode : I → Option O) : List I → Option O
  | [] => none
  | i :: rest => (decode i).orElse (fun _ => firstDecoded decode rest)

/-- Rejection of a record stream is exactly rejection of every record, including the
zero-sample branch. This pathwise statement needs no independence assumption. -/
theorem first_decoded_eq_none {I O : Type*} (decode : I → Option O) (records : List I) :
    firstDecoded decode records = none ↔ ∀ i ∈ records, decode i = none := by
  induction records with
  | nil => simp [firstDecoded]
  | cons i rest ih =>
      cases h : decode i <;> simp [firstDecoded, h, ih]

end Qatlib.Concepts.FourierRecovery.ModularFourier
