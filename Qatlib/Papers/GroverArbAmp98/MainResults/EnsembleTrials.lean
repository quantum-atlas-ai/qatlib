/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroverArbAmp98.MainResults.ReadoutPair

@[expose] public section

/-!
# Fresh preparations at the two integer readouts

On p. 5 of arXiv:quant-ph/9807027v2 the input information need not
be known. A finite distribution on normalized pure inputs allows
different preparations in consecutive trials. The coin probabilities
are common to all samples. We average the linear identity before
taking the maximum, so there is no shared hidden phase assumption.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroverArbAmp98.MainResults.EnsembleTrials

open Qatlib.Papers.GroverArbAmp98.MainResults.Dynamics
open Qatlib.Papers.GroverArbAmp98.MainResults.IntegerSpacing
open Qatlib.Papers.GroverArbAmp98.MainResults.ReadoutPair

variable {r m : ℕ} {ι : Type} [Fintype ι]

/-- Mean of a real statistic over freshly prepared initial states. -/
def mean (μ : ι → ℝ) (x : ι → Amps r m) (f : Amps r m → ℝ) : ℝ :=
  ∑ i, μ i * f (x i)

/-- Marginal Born probability in the first experiment. -/
def firstMass (μ : ι → ℝ) (x : ι → Amps r m) (t : ℕ) : ℝ :=
  mean μ x (fun v => read v t)

/-- Marginal Born probability after drawing an independent state and
selecting the second circuit using only the marked fraction. -/
def secondMass (μ : ι → ℝ) (x : ι → Amps r m) (t : ℕ) : ℝ :=
  mean μ x (fun v => second v t)

/-- Success of two independent trials, including the case of a second
hit after a first miss. -/
def pairSuccess (p q : ℝ) : ℝ := p + (1 - p) * q

/-- Explicit marginal and miss law of the product experiment. -/
theorem product_law {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    max p q ≤ pairSuccess p q ∧ pairSuccess p q ≤ 1 ∧
      1 - pairSuccess p q = (1 - p) * (1 - q) := by
  unfold pairSuccess
  exact ⟨max_le (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hp.2) hq.1))
    (by linarith [mul_nonneg hp.1 (sub_nonneg.mpr hq.2)]),
    by linarith [mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.2)], by ring⟩

private theorem convex {p a b : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    (1 - p) * a + p * b ∈ Set.Icc (0 : ℝ) 1 := by
  have h := sub_nonneg.mpr hp.2
  exact ⟨add_nonneg (mul_nonneg h ha.1) (mul_nonneg hp.1 hb.1),
    by linarith [mul_le_of_le_one_right h ha.2, mul_le_of_le_one_right hp.1 hb.2]⟩

/-- Normalization and the source marked fraction suffice for both marginals. -/
theorem read_probabilities (hr : 1 ≤ r) (hrm : r ≤ m) (v : Amps r m)
    (hv : probMarked v + probUnmarked v = 1) (t : ℕ) :
    read v t ∈ Set.Icc (0 : ℝ) 1 ∧ second v t ∈ Set.Icc (0 : ℝ) 1 := by
  have h (k : ℕ) : read v k ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨h₀,h₁,h₂⟩ := read_bounds hr (hr.trans hrm) v hv k
    exact ⟨h₀, h₁.trans h₂⟩
  have hd := (frequency_range hr hrm).1
  exact ⟨h t, convex (chance_mem hd.1 hd.2) (h _) (h _)⟩

/-- The probability of hitting a marked item in one independently
selected experiment equals the mean of the input baselines. -/
theorem mixture_identity (hr : 1 ≤ r) (hrm : r ≤ m) (μ : ι → ℝ) (x : ι → Amps r m)
    (t : ℕ) :
    let p := firstChance (frequency r m)
    p * firstMass μ x t + (1 - p) * secondMass μ x t = mean μ x Pav := by
  intro p
  unfold firstMass secondMass mean
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := one_average hr hrm (x i) t
  rw [choose, Nat.add_zero] at h
  change p * read (x i) t + (1 - p) * second (x i) t = Pav (x i) at h
  rw [← h]
  ring

private theorem mean_mem {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hm : ∑ i, μ i = 1)
    {f : ι → ℝ} (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i, μ i * f i ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hμ i) (hf i).1),
    (Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right (hμ i) (hf i).2)).trans_eq hm⟩

/-- The common coin law bounds the two averaged marginals and their
independent product. The benchmark even allows a separate continuous
peak for each sampled input. -/
theorem ensemble_success (hr : 1 ≤ r) (hrm : r ≤ m) {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (hm : ∑ i, μ i = 1) (x : ι → Amps r m)
    (hx : ∀ i, probMarked (x i) + probUnmarked (x i) = 1) (t : ℕ) :
    let p := firstMass μ x t
    let q := secondMass μ x t
    mean μ x Pmax / 2 ≤ mean μ x Pav ∧ mean μ x Pav ≤ max p q ∧
      max p q ≤ pairSuccess p q ∧ pairSuccess p q ≤ 1 ∧
      1 - pairSuccess p q = (1 - p) * (1 - q) := by
  intro p q
  have hp : p ∈ Set.Icc (0 : ℝ) 1 :=
    mean_mem hμ hm fun i => (read_probabilities hr hrm _ (hx i) t).1
  have hq : q ∈ Set.Icc (0 : ℝ) 1 :=
    mean_mem hμ hm fun i => (read_probabilities hr hrm _ (hx i) t).2
  refine ⟨?_, ?_, product_law hp hq⟩
  · unfold mean
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by rw [Pmax_eq]; linarith [DeltaP_le_Pav (x i)]) (hμ i)
  · have hd := (frequency_range hr hrm).1
    have hc := first_mem hd.1 hd.2
    let c := firstChance (frequency r m)
    have he : c * p + (1 - c) * q = mean μ x Pav := mixture_identity hr hrm μ x t
    rw [← he]
    have ha := mul_le_mul_of_nonneg_left (le_max_left p q) hc.1
    have hb := mul_le_mul_of_nonneg_left (le_max_right p q) (sub_nonneg.mpr hc.2)
    unfold c
    linarith only [ha,hb]

/-- The repeated fixed input is the special case without any sampling
uncertainty. It also admits the exact half-period schedule when available. -/
theorem fixed_success (hr : 1 ≤ r) (hrm : r ≤ m) (x : Amps r m)
    (hx : probMarked x + probUnmarked x = 1) (t : ℕ) :
    Pmax x / 2 ≤ pairSuccess (read x t) (second x t) ∧
      pairSuccess (read x t) (second x t) ≤ 1 := by
  obtain ⟨hp,hq⟩ := read_probabilities hr hrm x hx t
  have h := product_law hp hq
  have h₀ : Pmax x / 2 ≤ Pav x := by rw [Pmax_eq]; linarith [DeltaP_le_Pav x]
  exact ⟨(h₀.trans (pair_average hr hrm x t)).trans h.1, h.2.1⟩

end Qatlib.Papers.GroverArbAmp98.MainResults.EnsembleTrials
