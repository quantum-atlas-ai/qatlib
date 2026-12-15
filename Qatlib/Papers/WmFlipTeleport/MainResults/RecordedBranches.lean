/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Information.Instruments.AdaptiveCP.BranchTrace.Instrument
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The recorded branches of weak-measurement teleportation

[DhanikSharmaMahanandia2025], §II.A.1, Eq. (7) adds kets over a classical WM record and a
channel Kraus index. Section III, Eq. (46) uses their unnormalized density sum. This module
realizes both expressions for the four-qubit resource at zero damping with explicit successful
and failed reversing outcomes. The example ends at resource preparation before Alice's Bell
readout. [Fixed arXiv v2](https://arxiv.org/pdf/2511.05155v2#page=3)
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.Measurement
open Matrix
open scoped BigOperators

namespace Qatlib.Papers.WmFlipTeleport.MainResults

/-- Last computational-basis bit, corresponding to Bob's transmitted qubit. -/
def bobBit (i : Fin 16) : Bool := i.val % 2 == 1

/-- Exchange the last bit while preserving Alice's three bits. -/
def toggled (i : Fin 16) : Fin 16 :=
  ⟨(i.val ^^^ 1) % 16, Nat.mod_lt _ (by decide)⟩

/-- The last-bit exchange is involutive. -/
private theorem toggled_toggled (i : Fin 16) : toggled (toggled i) = i := by
  have all : ∀ j : Fin 16, toggled (toggled j) = j := by decide +kernel
  exact all i

/-- Eq. (2)'s flip lifted to Bob's qubit, controlled by Alice's WM record. -/
noncomputable def controlledFlip (outcome : Bool) : Operator 16 :=
  if outcome then Matrix.of (fun i j => if j = toggled i then 1 else 0) else 1

/-- The same recorded flip is its own inverse. -/
theorem controlled_flip_sq (outcome : Bool) :
    controlledFlip outcome * controlledFlip outcome = 1 := by
  cases outcome with
  | false => simp [controlledFlip]
  | true =>
    ext i j
    change (∑ k, (if k = toggled i then (1 : ℂ) else 0) *
      (if j = toggled k then 1 else 0)) = (1 : Operator 16) i j
    rw [Finset.sum_eq_single (toggled i)]
    · simp [toggled_toggled, Matrix.one_apply, eq_comm]
    · intro k _ hk
      simp [hk]
    · simp

/-- At r=0, the ADC Kraus family from Eq. (6) consists of identity and a zero jump. -/
noncomputable def zeroDamping (jump : Bool) : Operator 16 :=
  if jump then 0 else 1

/-- The real amplitude of a recorded WM result. -/
noncomputable def weakCoeff (outcome : Bool) (i : Fin 16) : ℝ :=
  if bobBit i = outcome then 4/5 else 3/5

/-- The real amplitude of the reversing outcome at fixed WM result. -/
noncomputable def reverseCoeff (outcome accepted : Bool) (i : Fin 16) : ℝ :=
  if accepted then
    if bobBit i = outcome then 1/2 else 1
  else
    if bobBit i = outcome then Real.sqrt 3 / 2 else 0

/-- Eq. (4)'s weak measurement at cosine 4/5 and sine 3/5. -/
noncomputable def weakMeasurement (outcome : Bool) : Operator 16 :=
  Matrix.diagonal fun i => (weakCoeff outcome i : ℂ)

/-- Eq. (5)'s q=1/2 success filter and its complementary failure Kraus operator. -/
noncomputable def reversal (outcome accepted : Bool) : Operator 16 :=
  Matrix.diagonal fun i => (reverseCoeff outcome accepted i : ℂ)

/-- The pre-flip, channel, post-flip and reversal word with its actual flags. -/
noncomputable def trajectory (outcome jump accepted : Bool) : Operator 16 :=
  reversal outcome accepted * (controlledFlip outcome * zeroDamping jump *
    controlledFlip outcome) * weakMeasurement outcome

/-- The zero-damping trajectory with the surviving channel outcome equals the two filters. -/
theorem trajectory_no_jump (outcome accepted : Bool) :
    trajectory outcome false accepted = reversal outcome accepted * weakMeasurement outcome := by
  simp [trajectory, zeroDamping, controlled_flip_sq]

/-- The ADC jump trajectory at zero damping contributes no state or probability. -/
theorem trajectory_jump_zero (outcome accepted : Bool) :
    trajectory outcome true accepted = 0 := by
  simp [trajectory, zeroDamping]

/-- The reduced Kraus family with the observed WM and success flags. -/
noncomputable def recordedKraus (record : Bool × Bool) : Operator 16 :=
  Matrix.diagonal fun i => ((reverseCoeff record.1 record.2 i * weakCoeff record.1 i : ℝ) : ℂ)

/-- The reduced branch retains the actual pre- and post-flip word with no ADC jump. -/
private theorem recorded_eq_trajectory (record : Bool × Bool) :
    recordedKraus record = trajectory record.1 false record.2 := by
  rw [trajectory_no_jump]
  simp [recordedKraus, reversal, weakMeasurement]

/-- Retaining successful and failed reversals makes the recorded Kraus family complete. -/
theorem recorded_complete :
    ∑ record : Bool × Bool, (recordedKraus record).conjTranspose * recordedKraus record = 1 := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Matrix.add_apply, Matrix.one_apply_eq]
    apply Complex.ext
    · cases h : bobBit i <;>
        simp [recordedKraus, reverseCoeff, weakCoeff, h] <;>
        nlinarith
    · simp [recordedKraus]
  · rw [Matrix.sum_apply, Matrix.one_apply_ne hij]
    exact Finset.sum_eq_zero fun record _ => by simp [recordedKraus, hij]

/-- The complete physical instrument on the four-qubit resource, with failure retained. -/
noncomputable def protectedInstrument : Instrument (Bool × Bool) 16 16 :=
  Instrument.ofKraus recordedKraus recorded_complete

/-- Eq. (1)'s state on |0000⟩, |0101⟩, |1010⟩ and |1111⟩. -/
noncomputable def resource : QState (Fin 16) :=
  fun i => if i = 0 ∨ i = 5 ∨ i = 10 ∨ i = 15 then ((1/2 : ℝ) : ℂ) else 0

/-- Successful ket associated to a fixed observed WM outcome. -/
noncomputable def retainedKet (outcome : Bool) : QState (Fin 16) :=
  recordedKraus (outcome, true) *ᵥ resource

/-- Both selected contributions, after forgetting Alice's WM record. -/
noncomputable def acceptedOutput (ρ : Operator 16) : Operator 16 :=
  protectedInstrument.branch (false, true) ρ + protectedInstrument.branch (true, true) ρ

/-- Eq. (46)'s density sum over both records and both ADC branches, for any input operator. -/
theorem accepted_output_eq_recorded_maps (ρ : Operator 16) :
    acceptedOutput ρ =
      ∑ outcome : Bool, ∑ jump : Bool, conjBranch (trajectory outcome jump true) ρ := by
  unfold acceptedOutput protectedInstrument
  rw [Instrument.ofKraus_branch, Instrument.ofKraus_branch]
  change conjBranch (recordedKraus (false, true)) ρ +
    conjBranch (recordedKraus (true, true)) ρ = _
  simp [recorded_eq_trajectory, trajectory_jump_zero, add_comm]

/-- Eq. (46)'s actual density sum for any input vector at these fixed control settings. -/
theorem accepted_output_eq_trajectory_sum (ψ : QState (Fin 16)) :
    acceptedOutput (outerProduct ψ) =
      outerProduct (trajectory false false true *ᵥ ψ) +
        outerProduct (trajectory true false true *ᵥ ψ) := by
  unfold acceptedOutput protectedInstrument
  rw [Instrument.ofKraus_branch, Instrument.ofKraus_branch]
  change conjBranch (recordedKraus (false, true)) (outerProduct ψ) +
      conjBranch (recordedKraus (true, true)) (outerProduct ψ) = _
  rw [conjBranch_outerProduct, conjBranch_outerProduct, recorded_eq_trajectory, recorded_eq_trajectory]

/-- The density sum for the displayed resource is the sum of its two retained outer products. -/
theorem accepted_output_eq_retained :
    acceptedOutput (outerProduct resource) =
      outerProduct (retainedKet false) + outerProduct (retainedKet true) := by
  rw [accepted_output_eq_trajectory_sum]
  simp only [retainedKet, recorded_eq_trajectory]

/-- The physical coarse-grained probability equals the trace of the accepted density. -/
theorem accepted_mass_trace (ρ : Operator 16) :
    instrumentProb protectedInstrument ρ (false, true) +
        instrumentProb protectedInstrument ρ (true, true) =
      (Matrix.trace (acceptedOutput ρ)).re := by
  simp [instrumentProb, acceptedOutput, Matrix.trace_add]

/-- The total computational-basis Born weight of a possibly unnormalized ket. -/
noncomputable def bornWeight (ψ : QState (Fin 16)) : ℝ := ∑ i, BornProb ψ i

/-- The particular four-qubit factorized Bell-pair resource is normalized. -/
theorem resource_weight : bornWeight resource = 1 := by
  norm_num [bornWeight, BornProb, resource, Fin.sum_univ_succ, Complex.norm_real]

/-- Eq. (7)'s coherent sum, with the zero Kraus indices suppressed. -/
noncomputable def coherentSum : QState (Fin 16) := retainedKet false + retainedKet true

/-- At the fixed parameters the sum of the two equally recorded kets equals the input. -/
private theorem coherent_eq_resource : coherentSum = resource := by
  funext i
  cases h : bobBit i <;>
    simp [coherentSum, retainedKet, recordedKraus, Matrix.mulVec_diagonal,
      resource, h, weakCoeff, reverseCoeff] <;>
    split <;> norm_num

/-- The success mass is 13/25 for the displayed resource and the actual recorded outcomes. -/
theorem recorded_success_mass : (Matrix.trace (acceptedOutput (outerProduct resource))).re = 13/25 := by
  rw [accepted_output_eq_retained, Matrix.trace_add, trace_outerProduct, trace_outerProduct]
  simp only [← Complex.normSq_eq_norm_sq]
  norm_num [retainedKet, recordedKraus, resource, bobBit, weakCoeff, reverseCoeff,
    Fin.sum_univ_succ, Complex.normSq_apply, mulVec_diagonal, Complex.mul_re, Complex.mul_im]

/-- The success mass computed directly from the actual complete instrument. -/
theorem recorded_outcome_probabilities :
    instrumentProb protectedInstrument (outerProduct resource) (false, true) +
      instrumentProb protectedInstrument (outerProduct resource) (true, true) = 13/25 := by
  rw [accepted_mass_trace, recorded_success_mass]

/-- These rational amplitudes come from an angle in the source's allowed range. -/
theorem angle_in_protocol_range :
    ∃ ω : ℝ, 0 ≤ ω ∧ ω ≤ Real.pi / 2 ∧
      Real.cos (ω / 2) = 4/5 ∧ Real.sin (ω / 2) = 3/5 := by
  let θ := Real.arccos (4/5 : ℝ)
  have hs : Real.sqrt 2 ≤ (8/5 : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hθ : θ ≤ Real.pi / 4 := Real.arccos_le_pi_div_four.mpr (by linarith)
  have ht : 2 * θ / 2 = θ := by ring
  refine ⟨2 * θ, mul_nonneg (by norm_num) (Real.arccos_nonneg _), by linarith, ?_, ?_⟩
  · rw [ht]
    exact Real.cos_arccos (by norm_num) (by norm_num)
  · rw [ht, show θ = Real.arccos (4/5 : ℝ) from rfl, Real.sin_arccos]
    have hh : (1 - (4/5 : ℝ) ^ 2) = (3/5 : ℝ) ^ 2 := by norm_num
    rw [hh, Real.sqrt_sq (by norm_num : 0 ≤ (3/5 : ℝ))]

/-- Literal printed ket with the square root of the physical success mass as denominator. -/
noncomputable def printedKet : QState (Fin 16) :=
  ((Real.sqrt ((Matrix.trace (acceptedOutput (outerProduct resource))).re) : ℂ)⁻¹) • coherentSum

/-- Eq. (7)'s printed ket has total Born weight 25/13 at an allowed Protocol I setting. -/
theorem printed_ket_born_weight : bornWeight printedKet = 25/13 := by
  rw [printedKet, coherent_eq_resource, recorded_success_mass]
  change (∑ i : Fin 16, ‖((Real.sqrt (13/25 : ℝ) : ℂ)⁻¹) * resource i‖ ^ 2) = _
  simp only [norm_mul, mul_pow, ← Finset.mul_sum]
  have hw : (∑ i : Fin 16, ‖resource i‖ ^ 2) = 1 := resource_weight
  rw [hw, mul_one, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Therefore the printed vector is not normalized, despite the denominator in Eq. (7). -/
theorem printed_ket_not_normalized : ¬ Normalized printedKet := by
  change bornWeight printedKet ≠ 1
  rw [printed_ket_born_weight]
  norm_num

end Qatlib.Papers.WmFlipTeleport.MainResults
