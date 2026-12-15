/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.SharedSettingRecords
public import Qatlib.Concepts.Circuit.Measurement.MbqcFlow.FlowDecision.MeasurementStatisticsDefs
public import Qatlib.Concepts.Information.Statistics.ShadowModels.ShadowChannel.FiniteEnsembleShadows
import Mathlib.Tactic

/-!
# Repeated computational-basis records of a finite unitary ensemble

The conditional measurement is the actual rotated projective POVM at a
specified U, including settings of zero prior mass. [ElbenRandMeas19],
equations (4), (5), (33), (34), uses ordered pairs of these records.
[ZhouLiuMulti23], Algorithm 1 and equation (4), uses two such records in Γ₂.
-/

@[expose] public section

namespace Qatlib.Concepts.MonteCarloMean.FinDistBounds

open Qatlib Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript
open scoped Classical BigOperators ComplexOrder

variable {S : Type} [Fintype S] {D : ℕ}

/-- The projective computational-basis measurement following a fixed unitary.
Each conjugated basis projector is its own Gram factor. -/
noncomputable def rotatedBasisPOVM (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ) (u : S) : FinitePOVM (Fin D) D where
  effect b := ensembleProjector U (u,b)
  effect_sum := ensembleProjector_sum_axis U hU u
  weight _ := 1
  weight_nonneg _ := by norm_num
  factor b := ensembleProjector U (u,b)
  effect_eq_factor b := by
    simp only [Complex.ofReal_one, one_smul, ensembleProjector_conjTranspose, ensembleProjector_idem U hU]

/-- Conditional Born record of the actual POVM at a setting, prior to any
averaging over settings. -/
noncomputable def rotatedBornLaw (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ) (ρ : Operator D)
    (hρ : IsDensityOperator ρ) (u : S) : FinDist (Fin D) :=
  povmRecordLaw (rotatedBasisPOVM U hU u) ρ hρ

omit [Fintype S] in
/-- The trace pairing with a rotated basis projector is the measured diagonal
entry, for any matrix including an inverse-channel observable. -/
theorem rotated_trace_diagonal (U : S → Operator D) (A : Operator D) (u : S) (b : Fin D) :
    Matrix.trace (ensembleProjector U (u,b)*A) = (U u*A*(U u)ᴴ) b b := by
  have key : ensembleProjector U (u,b)*A = (U u)ᴴ * (Projector {b} * (U u*A)) := by
    simp only [ensembleProjector, Matrix.mul_assoc]
  rw [key, Matrix.trace_mul_comm, Matrix.mul_assoc, trace_projector_singleton_mul]

omit [Fintype S] in
/-- Actual diagonal readout equals the trace of the rotated basis effect. -/
theorem rotated_born_prob (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ) (ρ : Operator D)
    (hρ : IsDensityOperator ρ) (u : S) (b : Fin D) :
    (rotatedBornLaw U hU ρ hρ u).prob b = ((U u*ρ*(U u)ᴴ) b b).re :=
  congrArg Complex.re (rotated_trace_diagonal U ρ u b)

/-- The probability of an ordered pair of outcomes on two fresh, possibly
different states is obtained from a single U and both Born diagonal entries. -/
theorem rotated_born_pair (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (ρ σ : Operator D) (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ)
    (u : S) (b c : Fin D) :
    (sharedSettingPair μ (rotatedBornLaw U hU ρ hρ) (rotatedBornLaw U hU σ hσ)).prob (u,b,c) =
      μ.prob u*(((U u*ρ*(U u)ᴴ) b b).re*((U u*σ*(U u)ᴴ) c c).re) := by
  rw [shared_setting_pair_prob, rotated_born_prob, rotated_born_prob]

/-- The global collision score equals (D+1) times the measured same-setting
overlap of the two probability vectors minus one. Equal inputs give the purity
statistic; this identity itself needs no design assumption. -/
theorem collision_score_expect (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (ρ σ : Operator D) (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    let p := rotatedBornLaw U hU ρ hρ
    let q := rotatedBornLaw U hU σ hσ
    (sharedSettingPair μ p q).expect (fun z => if z.2.1=z.2.2 then (D:ℝ) else -1) =
      ((D:ℝ)+1)*μ.expect (fun u => ∑ b, (p u).prob b*(q u).prob b)-1 := by
  intro p q
  rw [shared_setting_pair_expect μ p q (fun _ b c => if b=c then (D:ℝ) else -1)]
  have row (u : S) (b : Fin D) : (q u).expect (fun c => if b=c then (D:ℝ) else -1) =
      ((D:ℝ)+1)*(q u).prob b-1 := by
    have h (c : Fin D) : (q u).prob c*(if b=c then (D:ℝ) else -1) =
        (if b=c then ((D:ℝ)+1)*(q u).prob c else 0)-(q u).prob c := by
      split_ifs <;> ring
    simp only [FinDist.expect, h, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, (q u).sum_one]
  simp_rw [row]
  have lin (u : S) : (p u).expect (fun b => ((D:ℝ)+1)*(q u).prob b-1) =
      ((D:ℝ)+1)*(∑ b, (p u).prob b*(q u).prob b)-1 := by
    simp only [FinDist.expect, mul_sub, mul_one, Finset.sum_sub_distrib, (p u).sum_one,
      Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    ring
  simp_rw [lin]
  simp only [FinDist.expect, mul_sub, mul_one, Finset.sum_sub_distrib, μ.sum_one, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  ring

/-- The trace pairing of the measured state with a second state sums the two conditional Born probabilities at matching outcomes. -/
private theorem born_overlap_pairing (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (ρ σ : Operator D) (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    (Matrix.trace (ensembleMeasurementMap μ U ρ*σ)).re =
      μ.expect (fun u => ∑ b, (rotatedBornLaw U hU ρ hρ u).prob b*(rotatedBornLaw U hU σ hσ u).prob b) := by
  rw [ensembleMeasurementMap_apply, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum,
    Fintype.sum_prod_type]
  simp only [FinDist.expect, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro b _
  have hr := povmRecordLaw_prob_complex (rotatedBasisPOVM U hU u) ρ hρ b
  have hs := povmRecordLaw_prob_complex (rotatedBasisPOVM U hU u) σ hσ b
  change ((rotatedBornLaw U hU ρ hρ u).prob b:ℂ) = Matrix.trace (ensembleProjector U (u,b)*ρ) at hr
  change ((rotatedBornLaw U hU σ hσ u).prob b:ℂ) = Matrix.trace (ensembleProjector U (u,b)*σ) at hs
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← hr, ← hs]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- Under the global second-moment frame identity, the measured collision
score gives the Hilbert–Schmidt overlap of any two density operators. Taking
the same density operator twice gives the purity of that state. -/
theorem collision_frame_overlap (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (frame : ∀ A : Operator D, ((D:ℂ)+1) • ensembleMeasurementMap μ U A = A + A.trace • 1)
    (ρ σ : Operator D) (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    (sharedSettingPair μ (rotatedBornLaw U hU ρ hρ) (rotatedBornLaw U hU σ hσ)).expect
      (fun z => if z.2.1=z.2.2 then (D:ℝ) else -1) = (Matrix.trace (ρ*σ)).re := by
  rw [collision_score_expect μ U hU ρ σ hρ hσ, ← born_overlap_pairing μ U hU ρ σ hρ hσ]
  have hm := congrArg (fun A : Operator D => (Matrix.trace (A*σ)).re) (frame ρ)
  simp only [hρ.2, one_smul, add_mul, one_mul, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.trace_add, Complex.add_re, hσ.2, Complex.one_re, smul_eq_mul, Complex.mul_re,
    Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero] at hm
  linarith

/-- Expectation of the local Hamming kernel on actual records of the two
states. The basis labels describe the subsystem's n sites of dimension d. -/
theorem hamming_score_expect (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (ρ σ : Operator D) (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ)
    (n d : ℕ) (label : Fin D ≃ (Fin n → Fin d)) :
    let weight := fun b c : Fin D =>
      (d:ℝ)^n * (-(d:ℝ))^(-(Finset.univ.filter fun i => label b i ≠ label c i).card : ℤ)
    (sharedSettingPair μ (rotatedBornLaw U hU ρ hρ) (rotatedBornLaw U hU σ hσ)).expect
      (fun z => weight z.2.1 z.2.2) =
      μ.expect (fun u => ∑ b, ∑ c, ((U u*ρ*(U u)ᴴ) b b).re *
        ((U u*σ*(U u)ᴴ) c c).re * weight b c) := by
  intro weight
  rw [shared_setting_pair_expect μ _ _ (fun _ b c => weight b c)]
  simp only [FinDist.expect, rotated_born_prob, Finset.mul_sum, mul_assoc]

end Qatlib.Concepts.MonteCarloMean.FinDistBounds
