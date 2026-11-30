/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SimplexDec98.MainResults.FourierSample
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Repeated simplex decoding by plurality

The output rule in [BargZhou1998], §3, Step 8 uses a highest-frequency outcome.
Theorem 4.1 compares two frequencies. In a single trial their difference belongs
to `{-1,0,1}`, so the tail estimate here uses Hoeffding's inequality for bounded
real variables. Ties are included in the adverse event. The guarantee is stated
on both distance margins of the source under resetting and independent trials.

[Author copy](https://user.eng.umd.edu/~abarg/reprints/rm1dq.pdf)
-/

namespace Qatlib.Papers.SimplexDec98.MainResults

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-- Count the observations of one message in a list of independent trial outcomes. -/
def frequency {m t : ℕ} (x : Fin t → BinaryVector m) (u : BinaryVector m) : ℕ :=
  (Finset.univ.filter fun i => x i = u).card

/-- Return a message of maximum observed frequency, with arbitrary tie breaking. -/
noncomputable def plurality {m t : ℕ} (x : Fin t → BinaryVector m) : BinaryVector m :=
  (Finset.exists_max_image Finset.univ (frequency x) Finset.univ_nonempty).choose

/-- The selected message has at least the frequency of every competitor. -/
theorem frequency_le_plurality {m t : ℕ} (x : Fin t → BinaryVector m) (v : BinaryVector m) :
    frequency x v ≤ frequency x (plurality x) :=
  (Finset.exists_max_image Finset.univ (frequency x) Finset.univ_nonempty).choose_spec.2
    v (Finset.mem_univ v)

variable {m : ℕ}

/-- A real-valued indicator for one output label. -/
private noncomputable def hit (u x : BinaryVector m) : ℝ := if x = u then 1 else 0

/-- The real sum of hit indicators is the observed frequency. -/
private theorem sum_hit {t : ℕ} (x : Fin t → BinaryVector m) (u : BinaryVector m) :
    (∑ i, hit u (x i)) = frequency x u := by
  simp [hit, frequency]

/-- The difference of two hits has range in `[-1,1]`. -/
private theorem hit_sub_mem_Icc (u v x : BinaryVector m) :
    hit v x - hit u x ∈ Set.Icc (-1) 1 := by
  simp only [hit, Set.mem_Icc]
  split_ifs <;> norm_num

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [MeasurableSpace (BinaryVector m)] [MeasurableSingletonClass (BinaryVector m)]

/-- The indicator of a singleton output is measurable. -/
private theorem measurable_hit (u : BinaryVector m) : Measurable (hit u) := by
  have he : hit u = ({u} : Set (BinaryVector m)).indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases h : x = u <;> simp [hit, h]
  rw [he]
  exact measurable_const.indicator (measurableSet_singleton _)

omit [IsProbabilityMeasure μ] in
/-- On one trial, the expected value of the indicator is the output's probability. -/
private theorem integral_hit {X : Ω → BinaryVector m} (hX : Measurable X)
    (u : BinaryVector m) :
    (∫ ω, hit u (X ω) ∂μ) = μ.real {ω | X ω = u} := by
  have he : (fun ω => hit u (X ω)) = {ω | X ω = u}.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    by_cases h : X ω = u <;> simp [hit, h]
  have hs : MeasurableSet {ω | X ω = u} := hX (measurableSet_singleton u)
  rw [he, integral_indicator_const 1 hs]
  simp

/-- Under independent trials, the probability that a competitor ties or beats the
true label is at most `exp(-t γ²/2)`, where `γ` is a lower bound on the probability gap. -/
theorem pair_frequency_error_bound {t : ℕ} (ht : 0 < t)
    (r : Word m) (X : Fin t → Ω → BinaryVector m) (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X μ)
    (hlaw : ∀ i a, μ.real {ω | X i ω = a} = sampleProbability r a)
    (u v : BinaryVector m) {γ : ℝ} (hγ : 0 ≤ γ)
    (hgap : γ ≤ sampleProbability r u - sampleProbability r v) :
    μ.real {ω | frequency (fun i => X i ω) u ≤ frequency (fun i => X i ω) v} ≤
      Real.exp (-(t : ℝ) * γ ^ 2 / 2) := by
  let gap := sampleProbability r u - sampleProbability r v
  let score (i : Fin t) (ω : Ω) := hit v (X i ω) - hit u (X i ω)
  let centered (i : Fin t) (ω : Ω) := score i ω + gap
  have hm (i : Fin t) : Measurable (score i) :=
    ((measurable_hit v).comp (hX i)).sub ((measurable_hit u).comp (hX i))
  have hi (i : Fin t) (a : BinaryVector m) : Integrable (fun ω => hit a (X i ω)) μ := by
    have hval : ∀ᵐ ω ∂μ, hit a (X i ω) ∈ Set.Icc (0 : ℝ) 1 :=
      ae_of_all μ fun ω => by by_cases h : X i ω = a <;> simp [hit, h]
    exact Integrable.of_mem_Icc 0 1 ((measurable_hit a).comp (hX i)).aemeasurable hval
  have hmean (i : Fin t) : (∫ ω, score i ω ∂μ) = -gap := by
    rw [show (fun ω => score i ω) = (fun ω => hit v (X i ω) - hit u (X i ω)) from rfl,
      integral_sub (hi i v) (hi i u), integral_hit (hX i), integral_hit (hX i), hlaw, hlaw]
    simp [gap]
  have hg (i : Fin t) : HasSubgaussianMGF (centered i) 1 μ := by
    have hb : ∀ᵐ ω ∂μ, score i ω ∈ Set.Icc (-1) 1 :=
      ae_of_all μ fun ω => hit_sub_mem_Icc u v (X i ω)
    have hsub := hasSubgaussianMGF_of_mem_Icc (hm i).aemeasurable hb
    convert hsub using 1
    · funext ω
      rw [hmean]
      exact (sub_neg_eq_add _ _).symm
    · norm_num
  have hc : iIndepFun centered μ := by
    exact hindep.comp (fun _ x => hit v x - hit u x + gap)
      (fun _ => ((measurable_hit v).sub (measurable_hit u)).add_const gap)
  have htR : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hε : 0 ≤ (t : ℝ) * γ := mul_nonneg htR.le hγ
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hc
    (s := Finset.univ) (c := fun _ => 1) (fun i _ => hg i) hε
  have hsubset : {ω | frequency (fun i => X i ω) u ≤ frequency (fun i => X i ω) v} ⊆
      {ω | (t : ℝ) * γ ≤ ∑ i : Fin t, centered i ω} := by
    intro ω hω
    have hf : (frequency (fun i => X i ω) u : ℝ) ≤ frequency (fun i => X i ω) v :=
      Nat.cast_le.mpr hω
    change (t : ℝ) * γ ≤ ∑ i : Fin t, (hit v (X i ω) - hit u (X i ω) + gap)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_hit, sum_hit]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hgap htR.le]
  refine (measureReal_mono hsubset).trans (htail.trans_eq ?_)
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    NNReal.coe_natCast]
  field_simp

/-- A uniform gap against all rival labels bounds the failure mass of plurality. -/
theorem plurality_error_bound_of_gap {t : ℕ} (ht : 0 < t)
    (r : Word m) (u : BinaryVector m) {γ : ℝ} (hγ : 0 ≤ γ)
    (hgap : ∀ v, u ≠ v → γ ≤ sampleProbability r u - sampleProbability r v)
    (X : Fin t → Ω → BinaryVector m) (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X μ)
    (hlaw : ∀ i a, μ.real {ω | X i ω = a} = sampleProbability r a) :
    μ.real {ω | plurality (fun i => X i ω) ≠ u} ≤
      blockLength m * Real.exp (-(t : ℝ) * γ ^ 2 / 2) := by
  classical
  let rivals := (Finset.univ : Finset (BinaryVector m)).erase u
  let event (v : BinaryVector m) :=
    {ω | frequency (fun i => X i ω) u ≤ frequency (fun i => X i ω) v}
  have hsubset : {ω | plurality (fun i => X i ω) ≠ u} ⊆ ⋃ v ∈ rivals, event v := by
    intro ω hω
    exact Set.mem_iUnion.2 ⟨plurality (fun i => X i ω),
      Set.mem_iUnion.2 ⟨Finset.mem_erase.2 ⟨hω, Finset.mem_univ _⟩,
        frequency_le_plurality _ _⟩⟩
  refine (measureReal_mono hsubset (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le rivals event).trans ?_)
  calc
    _ ≤ ∑ _v ∈ rivals, Real.exp (-(t : ℝ) * γ ^ 2 / 2) := by
      apply Finset.sum_le_sum
      intro v hv
      have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
      exact pair_frequency_error_bound ht r X hX hindep hlaw u v hγ (hgap v huv)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      unfold blockLength
      exact_mod_cast Finset.card_le_univ rivals

/-- Within relative radius `1/4 - θ`, independent Walsh trials followed by plurality
return the true message except with probability at most
`|C| exp(-t (16θ²)²/2)`. The trial law is the Born law of `samplingCircuit`. -/
theorem plurality_error_bound {t : ℕ} (ht : 0 < t)
    (r : Word m) (u : BinaryVector m) {θ : ℝ} (hθ : 0 ≤ θ)
    (hr : (hammingDist r (encode u) : ℝ) ≤ blockLength m * (1 / 4 - θ))
    (X : Fin t → Ω → BinaryVector m) (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X μ)
    (hlaw : ∀ i a, μ.real {ω | X i ω = a} = sampleProbability r a) :
    μ.real {ω | plurality (fun i => X i ω) ≠ u} ≤
      blockLength m * Real.exp (-(t : ℝ) * (16 * θ ^ 2) ^ 2 / 2) := by
  exact plurality_error_bound_of_gap ht r u (by positivity)
    (fun _ huv => sample_probability_gap r huv hθ hr) X hX hindep hlaw

end Probability

/-- The probability mass function of the measured register in one trial. -/
noncomputable def trialLaw (r : Word m) : PMF (BinaryVector m) :=
  PMF.ofFintype (fun u => ENNReal.ofReal (sampleProbability r u)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg, sum_sample_probability, ENNReal.ofReal_one]
    intro u _
    rw [sample_probability_eq]
    exact sq_nonneg _)

/-- Independent runs on fresh registers have the product of the single-trial laws. -/
noncomputable def jointTrialLaw (r : Word m) (t : ℕ) :
    Measure (Fin t → BinaryVector m) :=
  Measure.pi fun _ => (trialLaw r).toMeasure

/-- The product law is a probability measure. -/
instance jointTrialLaw_isProbabilityMeasure (r : Word m) (t : ℕ) :
    IsProbabilityMeasure (jointTrialLaw r t) := by
  unfold jointTrialLaw
  infer_instance

/-- A coordinate of the product law has the exact single-trial Born probability. -/
theorem joint_trial_law_coordinate {t : ℕ} (r : Word m) (i : Fin t) (u : BinaryVector m) :
    (jointTrialLaw r t).real {x | x i = u} = sampleProbability r u := by
  have hm := (measurePreserving_eval (fun _ : Fin t => (trialLaw r).toMeasure) i).map_eq
  change ((jointTrialLaw r t) ((fun x => x i) ⁻¹' {u})).toReal = _
  rw [← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton u)]
  change (((jointTrialLaw r t).map (fun x => x i)) {u}).toReal = _
  rw [show (jointTrialLaw r t).map (fun x => x i) = (trialLaw r).toMeasure from hm,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton u), trialLaw, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal]
  rw [sample_probability_eq]
  exact sq_nonneg _

/-- The implemented decoder on the product of freshly prepared Walsh trials has
exponentially small error at each fixed positive margin within the correction radius. -/
theorem repeated_decoding_error {t : ℕ} (ht : 0 < t) (r : Word m) (u : BinaryVector m)
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hr : (hammingDist r (encode u) : ℝ) ≤ blockLength m * (1 / 4 - θ)) :
    (jointTrialLaw r t).real {x | plurality x ≠ u} ≤
      blockLength m * Real.exp (-(t : ℝ) * (16 * θ ^ 2) ^ 2 / 2) := by
  have hi : iIndepFun (fun i (x : Fin t → BinaryVector m) => x i) (jointTrialLaw r t) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  exact plurality_error_bound ht r u hθ hr _ (fun i => measurable_pi_apply i) hi
    (joint_trial_law_coordinate r)

/-- On the source's two-margin promise, the fresh-register Walsh decoder's
failure probability is at most `n exp(-8tθ⁴)`. -/
theorem decoding_error_of_margins {t : ℕ} (ht : 0 < t) {r : Word m} {u : BinaryVector m}
    {θ : ℝ} (hθ : 0 ≤ θ) (h : HasDecodingMargins r u θ) :
    (jointTrialLaw r t).real {x | plurality x ≠ u} ≤
      blockLength m * Real.exp (-(t : ℝ) * (4 * θ ^ 2) ^ 2 / 2) := by
  have hi : iIndepFun (fun i (x : Fin t → BinaryVector m) => x i) (jointTrialLaw r t) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  exact plurality_error_bound_of_gap ht r u (by positivity)
    (fun _ hv => sample_probability_gap_of_margins hθ h hv) _
    (fun i => measurable_pi_apply i) hi (joint_trial_law_coordinate r)

/-- Round the logarithmic trial budget up, with at least one trial even for a
length-one code. -/
noncomputable def logarithmicTrials (m c₀ : ℕ) : ℕ :=
  max 1 ⌈(c₀ : ℝ) * Real.log (blockLength m)⌉₊

/-- The rounded schedule has the failure exponent of [BargZhou1998], Theorem 4.1.
The counts charge the same fresh Walsh trials, with either direct phase access
or the clean compute-sign-uncompute implementation of each phase call. -/
theorem logarithmic_decoding_spec {r : Word m} {u : BinaryVector m} {θ : ℝ}
    (hθ : 0 ≤ θ) (hhalf : θ ≤ 1 / 2) (h : HasDecodingMargins r u θ) (c₀ : ℕ) :
    let t := logarithmicTrials m c₀
    (jointTrialLaw r t).real {x | plurality x ≠ u} ≤
        blockLength m ^ (1 - 32 * (c₀ : ℝ) * θ ^ 6 : ℝ) ∧
      ((List.replicate t (samplingCircuit m)).map
        Qatlib.Foundations.QueryWordCore.Circuit.QueryCount).sum = t ∧
      ((List.replicate t (valueSamplingCircuit m)).map
        Qatlib.Foundations.QueryWordCore.Circuit.QueryCount).sum = 2 * t ∧
      ((List.replicate t (valueSamplingCircuit m)).map
        Qatlib.Foundations.QueryWordCore.Circuit.GateCount).sum = 3 * t := by
  let t := logarithmicTrials m c₀
  have ht : 0 < t := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have ht' : (c₀ : ℝ) * Real.log (blockLength m) ≤ t :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hn := block_length_pos m
  have hn₁ : 1 ≤ blockLength m := by
    unfold blockLength
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (BinaryVector m))
  have hlog := Real.log_nonneg hn₁
  have hpow : 32 * θ ^ 6 ≤ 8 * θ ^ 4 := by
    have hs : 4 * θ ^ 2 ≤ 1 := by nlinarith [mul_nonneg hθ (sub_nonneg.mpr hhalf)]
    calc
      _ = (8 * θ ^ 4) * (4 * θ ^ 2) := by ring
      _ ≤ (8 * θ ^ 4) * 1 := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := mul_one _
  refine ⟨(decoding_error_of_margins ht hθ h).trans ?_, sampling_word_counts m t⟩
  calc
    _ ≤ blockLength m * Real.exp (-(32 * (c₀ : ℝ) * θ ^ 6 * Real.log (blockLength m))) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hn.le
      have h₁ := mul_le_mul_of_nonneg_right hpow
        (mul_nonneg (Nat.cast_nonneg c₀) hlog)
      have h₂ := mul_le_mul_of_nonneg_right ht' (show 0 ≤ 8 * θ ^ 4 by positivity)
      linarith only [h₁, h₂]
    _ = _ := by
      conv_lhs =>
        arg 1
        rw [← Real.exp_log hn]
      rw [Real.rpow_def_of_pos hn, ← Real.exp_add]
      congr 1
      ring

end Qatlib.Papers.SimplexDec98.MainResults
