/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.BayesianPDEAn26.LossBounds.StatisticalError
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration for the finite-shot probabilities

[AnLiTangXiong2026], Lemma 4.3, estimates an additive Hadamard probability
and a relative projected-success probability. The generating function is computed
in the actual product measure on independent Boolean outcomes.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.BayesianPDEAn26.LossBounds

open Qatlib.Papers.BayesianPDEAn26.LossBounds
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators

/-- A Boolean outcome encoded as a real indicator. -/
private def bit (b : Bool) : ℝ := if b then 1 else 0

/-- Integration against the Boolean sampling measure is the exact two-point average. -/
private theorem bit_integral (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (f : Bool → ℝ) :
    ∫ b, f b ∂bernoulliMeasure p = (1-p)*f false + p*f true := by
  let : IsFiniteMeasure (ENNReal.ofReal (1 - p) • Measure.dirac false) :=
    (Measure.dirac false).smul_finite ENNReal.ofReal_ne_top
  let : IsFiniteMeasure (ENNReal.ofReal p • Measure.dirac true) :=
    (Measure.dirac true).smul_finite ENNReal.ofReal_ne_top
  rw [bernoulliMeasure,integral_add_measure (Integrable.of_finite) (Integrable.of_finite)]
  simp [integral_smul_measure,ENNReal.toReal_ofReal hp,ENNReal.toReal_ofReal (sub_nonneg.mpr hp1),
    smul_eq_mul]

/-- Central Bernoulli sum used in the Markov bound. -/
private def centeredSum {n : ℕ} (p : ℝ) (ω : Fin n → Bool) : ℝ := ∑ i, (bit (ω i) - p)

/-- The true product law factors the generating function into the nth power
of the centered single-shot generating function. -/
private theorem iid_mgf (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    mgf (@centeredSum n p) (Measure.pi (fun _ : Fin n => bernoulliMeasure p)) t =
      mgf (fun b => bit b - p) (bernoulliMeasure p) t ^ n := by
  let := isProbabilityMeasure_bernoulliMeasure p hp hp1
  unfold mgf centeredSum
  simp only [Finset.mul_sum,Real.exp_sum]
  simpa using (integral_fintype_prod_eq_pow (ι := Fin n) (μ := bernoulliMeasure p)
    (fun b => exp (t * (bit b-p))))

/-- The centered-flag MGF obeys the Hoeffding constant for an interval of width one. -/
private theorem additive_mgf (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    mgf (fun b => bit b - p) (bernoulliMeasure p) t ≤ exp (t^2/8) := by
  let := isProbabilityMeasure_bernoulliMeasure p hp hp1
  have hr : ∀ᵐ b ∂bernoulliMeasure p, bit b-p ∈ Set.Icc (-p) (1-p) :=
    Filter.Eventually.of_forall fun b => by cases b <;> simp [bit,Set.mem_Icc]
  have hc : ∫ b, (bit b-p) ∂bernoulliMeasure p = 0 := by
    rw [bit_integral p hp hp1]; simp [bit]; ring
  have hg := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (Measurable.of_discrete.aemeasurable) hr hc).mgf_le t
  have hw : 1-p-(-p) = 1 := by ring
  rw [hw] at hg
  convert hg using 2; norm_num; ring

/-- Over the range of tilts used for the projection experiment, the centered MGF
has a quadratic bound proportional to p. -/
private theorem relative_mgf (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (ht : |t| ≤ 1/8) :
    mgf (fun b => bit b-p) (bernoulliMeasure p) t ≤ exp ((2/3)*p*t^2) := by
  have hsmall : exp t ≤ 1+t+(2/3)*t^2 := by
    have h := Real.exp_bound (show |t| ≤ 1 by linarith) (by decide : 0 < 3)
    norm_num [Finset.sum_range_succ] at h
    have he := (abs_le.mp h).2
    have h3 : |t|^3 ≤ (1/8)*t^2 := by
      rw [pow_succ, sq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right ht (sq_nonneg t)
    nlinarith [sq_nonneg t]
  unfold mgf
  rw [bit_integral p hp hp1]
  simp only [bit, Bool.false_eq_true, ↓reduceIte,zero_sub,mul_neg]
  have he : exp (t*(1-p)) = exp (-t*p)*exp t := by rw [←Real.exp_add]; congr 1; ring
  rw [he]
  calc
    _ = exp (-t*p) * (1 + p*(exp t-1)) := by rw [neg_mul]; ring
    _ ≤ exp (-t*p) * exp (p*(exp t-1)) := by
      gcongr
      linarith [Real.add_one_le_exp (p*(exp t-1))]
    _ ≤ _ := by
      rw [←Real.exp_add,Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left hsmall hp]

/-- Convert a uniform signed MGF bound at the two chosen tilts into two-sided
concentration for the empirical frequency under the paper's sampling measure. -/
private theorem empirical_tail (p a t B : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (hn : 0 < n)
    (ht : 0 ≤ t)
    (hpos : mgf (fun b => bit b-p) (bernoulliMeasure p) t ≤ exp B)
    (hneg : mgf (fun b => bit b-p) (bernoulliMeasure p) (-t) ≤ exp B) :
    (Measure.pi (fun _ : Fin n => bernoulliMeasure p)).real {ω | a ≤ |empiricalFreq ω - p|} ≤
      2 * exp (n*(B-t*a)) := by
  classical
  let := isProbabilityMeasure_bernoulliMeasure p hp hp1
  let μ := Measure.pi (fun _ : Fin n => bernoulliMeasure p)
  have hsum (ω : Fin n → Bool) : centeredSum p ω = (n : ℝ)*(empiricalFreq ω-p) := by
    unfold centeredSum empiricalFreq
    rw [Finset.sum_sub_distrib]
    have hbit : ∑ i, bit (ω i) = ((Finset.univ.filter (fun i => ω i = true)).card : ℝ) := by
      simp [bit]
    rw [hbit]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr hn.ne']
  have hupper := measure_ge_le_exp_mul_mgf (X := @centeredSum n p) (μ := μ) (n*a) ht Integrable.of_finite
  have hlower := measure_le_le_exp_mul_mgf (X := @centeredSum n p) (μ := μ) (-(n*a)) (neg_nonpos.mpr ht) Integrable.of_finite
  have htbound (t' : ℝ) (hmg : mgf (fun b => bit b-p) (bernoulliMeasure p) t' ≤ exp B) :
      mgf (@centeredSum n p) μ t' ≤ exp (n*B) := by
    rw [iid_mgf p t' hp hp1,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (mgf_nonneg (μ := bernoulliMeasure p)) hmg n
  have subset : {ω : Fin n → Bool | a ≤ |empiricalFreq ω - p|} ⊆
      {ω | (n : ℝ) * a ≤ centeredSum p ω} ∪ {ω | centeredSum p ω ≤ -((n : ℝ) * a)} := by
    intro ω hx
    change a ≤ |empiricalFreq ω-p| at hx
    rcases (le_abs.mp hx) with h|h
    · exact Or.inl (by rw [Set.mem_ofPred_eq,hsum]; exact mul_le_mul_of_nonneg_left h (by positivity))
    · right
      rw [Set.mem_ofPred_eq,hsum]
      nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (n:ℝ) by positivity)]
  apply (measureReal_mono subset).trans
  apply (measureReal_union_le _ _).trans
  have hx := mul_le_mul_of_nonneg_left (htbound t hpos) (Real.exp_pos (-(t)*(n*a))).le
  have hy := mul_le_mul_of_nonneg_left (htbound (-t) hneg) (Real.exp_pos (-(-t)*(-(n*a)))).le
  have he : exp (-t*(n*a)) * exp (n*B) = exp (n*(B-t*a)) := by rw [←Real.exp_add]; congr 1; ring
  have he' : exp (-(-t)*(-(n*a))) * exp (n*B) = exp (n*(B-t*a)) := by rw [←Real.exp_add]; congr 1; ring
  rw [he] at hx
  rw [he'] at hy
  linarith

/-- The real empirical Hadamard frequency has the source's two-sided additive tail. -/
theorem hadamard_shot_tail (p a : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (ha : 0 ≤ a)
    (n : ℕ) (hn : 0 < n) :
    (Measure.pi (fun _ : Fin n => bernoulliMeasure p)).real {ω | a ≤ |empiricalFreq ω-p|} ≤
      2 * exp (-2*n*a^2) := by
  have h := empirical_tail p a (4*a) ((4*a)^2/8) hp hp1 n hn (mul_nonneg (by norm_num) ha)
    (additive_mgf p _ hp hp1) (by simpa using additive_mgf p (-(4*a)) hp hp1)
  convert h using 3; ring

/-- The projected-success frequency has a multiplicative two-sided tail with
the numerical constant 192 in Lemma 4.3. -/
theorem projected_shot_tail (p ε : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (he : 0 ≤ ε) (he1 : ε ≤ 1)
    (n : ℕ) (hn : 0 < n) :
    (Measure.pi (fun _ : Fin n => bernoulliMeasure p)).real {ω | ε*p/8 ≤ |empiricalFreq ω-p|} ≤
      2 * exp (-(n:ℝ)*p*ε^2/192) := by
  have ht : |ε/8| ≤ 1/8 := by rw [abs_of_nonneg (by positivity)]; linarith
  have h := empirical_tail p (ε*p/8) (ε/8) ((2/3)*p*(ε/8)^2) hp hp1 n hn (div_nonneg he (by norm_num))
    (relative_mgf p _ hp hp1 ht) (by simpa using relative_mgf p (-(ε/8)) hp hp1 (by simpa using ht))
  convert h using 3; ring

/-- The two shot budgets in the proof of Lemma 4.3 guarantee the requested
confidence and positive empirical projection mass on the same event. -/
theorem normalized_loss_confidence (pH pS ε ρ : ℝ) (hH0 : 0 ≤ pH) (hH1 : pH ≤ 1)
    (hS0 : 0 < pS) (hS1 : pS ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hCS : |2 * pH - 1| ≤ Real.sqrt pS)
    (nH nS : ℕ)
    (budgetH : 128 * Real.log (4 / ρ) / (pS * ε ^ 2) ≤ nH)
    (budgetS : 192 * Real.log (4 / ρ) / (pS * ε ^ 2) ≤ nS) :
    1 - ρ ≤ (sampleMeasure pH pS nH nS).real
      {ω | 0 < empiricalFreq ω.2 ∧
        |estLoss (empiricalFreq ω.1) (empiricalFreq ω.2) - estLoss pH pS| ≤ ε} := by
  let := isProbabilityMeasure_bernoulliMeasure pH hH0 hH1
  let := isProbabilityMeasure_bernoulliMeasure pS hS0.le hS1
  let μH := Measure.pi (fun _ : Fin nH => bernoulliMeasure pH)
  let μS := Measure.pi (fun _ : Fin nS => bernoulliMeasure pS)
  let μ := μH.prod μS
  let A : Set (Fin nH → Bool) := {ω | ε * Real.sqrt pS / 16 ≤ |empiricalFreq ω - pH|}
  let B : Set (Fin nS → Bool) := {ω | ε * pS / 8 ≤ |empiricalFreq ω - pS|}
  let bad := (A ×ˢ Set.univ) ∪ (Set.univ ×ˢ B)
  have tail (n c : ℝ) (hc : 0 < c) (h : c * Real.log (4 / ρ) / (pS * ε ^ 2) ≤ n) :
      2 * Real.exp (-n * pS * ε ^ 2 / c) ≤ ρ / 2 := by
    have hd : 0 < pS * ε ^ 2 := by positivity
    have hmul := (div_le_iff₀ hd).mp h
    have hex : -n * pS * ε ^ 2 / c ≤ -Real.log (4 / ρ) := by
      apply (div_le_iff₀ hc).2
      nlinarith only [hmul]
    calc
      2 * Real.exp (-n * pS * ε ^ 2 / c) ≤ 2 * Real.exp (-Real.log (4 / ρ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex) (by norm_num)
      _ = ρ / 2 := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
        field_simp
        norm_num
  have hlog : 0 < Real.log (4 / ρ) :=
    Real.log_pos ((lt_div_iff₀ hρ0).2 (by linarith))
  have positive_count {n : ℕ} {c : ℝ} (hc : 0 < c)
      (h : c * Real.log (4 / ρ) / (pS * ε ^ 2) ≤ (n : ℝ)) : 0 < n := by
    have hpos : 0 < c * Real.log (4 / ρ) / (pS * ε ^ 2) := by positivity
    exact_mod_cast hpos.trans_le h
  have hnH := positive_count (by norm_num) budgetH
  have hnS := positive_count (by norm_num) budgetS
  have hA : μH.real A ≤ ρ / 2 := by
    have h := hadamard_shot_tail pH (ε * Real.sqrt pS / 16) hH0 hH1 (by positivity) nH hnH
    have he : -2 * (nH : ℝ) * (ε * Real.sqrt pS / 16) ^ 2 =
        -(nH : ℝ) * pS * ε ^ 2 / 128 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hS0.le]
      ring
    rw [he] at h
    exact h.trans (tail nH 128 (by norm_num) budgetH)
  have hB : μS.real B ≤ ρ / 2 :=
    (projected_shot_tail pS ε hS0.le hS1 hε0.le hε1 nS hnS).trans
      (tail nS 192 (by norm_num) budgetS)
  have hbad : μ.real bad ≤ ρ := by
    apply (measureReal_union_le _ _).trans
    simp only [μ, measureReal_prod_prod, probReal_univ, mul_one, one_mul]
    linarith
  change 1 - ρ ≤ μ.real _
  apply le_trans _ (measureReal_mono (s₁ := badᶜ) ?_)
  · rw [measureReal_compl (MeasurableSet.of_discrete : MeasurableSet bad), probReal_univ]
    linarith
  intro ω hω
  have hω' : ω ∉ (A ×ˢ Set.univ) ∪ (Set.univ ×ˢ B) := hω
  have ha : ω.1 ∉ A := fun h => hω' (Or.inl ⟨h, Set.mem_univ _⟩)
  have hb : ω.2 ∉ B := fun h => hω' (Or.inr ⟨Set.mem_univ _, h⟩)
  have ha' : |empiricalFreq ω.1 - pH| ≤ ε * Real.sqrt pS / 16 := (lt_of_not_ge ha).le
  have hb' : |empiricalFreq ω.2 - pS| ≤ ε * pS / 8 := (lt_of_not_ge hb).le
  refine ⟨?_, estimator_deviation_bound _ _ _ _ _ hS0 hε0 hε1 hCS ha' hb'⟩
  have hlo := (abs_le.mp hb').1
  have hεp := mul_le_mul_of_nonneg_right hε1 hS0.le
  linarith

end Qatlib.Papers.BayesianPDEAn26.LossBounds
