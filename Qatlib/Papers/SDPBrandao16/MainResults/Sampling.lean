/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SDPBrandao16.MainResults.ProbabilityModel
public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.Concentration.ProbabilityInterfaces
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite Gibbs-index sampling in the SDP oracle

For [BrandaoSvore2017, Algorithm 10 and Lemma 11](https://arxiv.org/abs/1609.05537v5),
one batch consists of independent draws from a fixed Gibbs-index law. The cost and trace
statistics use the same draws. Hoeffding controls both statistics with a union bound, so
their errors need not be independent. The trace bound includes the bias of the input
coordinatewise estimates as in Eq. (42). The cost bound scales with the input cost range.

The Gibbs-index law and the input trace estimates are supplied to this result. State
preparation, trace measurement circuits, and the existence of an accepted grid point
are separate steps of the oracle.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces

namespace Qatlib.Papers.SDPBrandao16.MainResults.Sampling

open ProbabilityModel

/-- The event in the SDP oracle's finite product law agrees with the shared finite distribution
interface. -/
theorem iid_product_prob_eq_event_mass {m M : ℕ}
    (q : FinDist (Fin m)) (P : (Fin M → Fin m) → Prop) :
    iidProductProb q.prob P =
      eventMass (independent (fun _ : Fin M => q)) P := by
  rw [iidProductProb, eventMass, Finset.sum_filter]
  rfl

/-- Implication of events preserves the order of their product probabilities. -/
theorem iid_product_prob_mono {m M : ℕ} (q : FinDist (Fin m))
    (P Q : (Fin M → Fin m) → Prop) (h : ∀ idx, P idx → Q idx) :
    iidProductProb q.prob P ≤ iidProductProb q.prob Q := by
  rw [iid_product_prob_eq_event_mass, iid_product_prob_eq_event_mass]
  exact eventMass_mono _ _ _ h

/-- The union of two events has product probability at most the sum of their probabilities. -/
theorem iid_product_prob_or_le {m M : ℕ} (q : FinDist (Fin m))
    (P Q : (Fin M → Fin m) → Prop) :
    iidProductProb q.prob (fun idx => P idx ∨ Q idx) ≤
      iidProductProb q.prob P + iidProductProb q.prob Q := by
  unfold iidProductProb
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro idx _
  by_cases hp : P idx <;> by_cases hq : Q idx <;> simp [hp, hq]
  exact Finset.prod_nonneg fun j _ => q.nonneg (idx j)

/-- An independent batch of positive size estimates the mean of a bounded coordinate function,
with the sample size and the squared interval width explicit in the tail exponent. -/
theorem empirical_mean_tail {m M : ℕ} (q : FinDist (Fin m))
    (f : Fin m → ℝ) (a b u : ℝ) (hM : 0 < M) (hab : a < b) (hu : 0 < u)
    (hf : ∀ i, f i ∈ Set.Icc a b) :
    iidProductProb (M := M) q.prob
        (fun idx => u < |(∑ i, q.prob i * f i) - (∑ j, f (idx j)) / (M : ℝ)|) ≤
      2 * Real.exp (-2 * (M : ℝ) * u ^ 2 / (b - a) ^ 2) := by
  let p : Fin M → FinDist (Fin m) := fun _ => q
  let w : Fin M → ℝ := fun _ => (M : ℝ)⁻¹
  have hcast : (0 : ℝ) < M := by exact_mod_cast hM
  have hwidth :
      (∑ j : Fin M, (w j) ^ 2 * (b - a) ^ 2) = (b - a) ^ 2 / (M : ℝ) := by
    simp [w]
    field_simp [hcast.ne']
  have hpos : 0 < ∑ j : Fin M, (w j) ^ 2 * (b - a) ^ 2 := by
    rw [hwidth]
    exact div_pos (sq_pos_of_pos (sub_pos.mpr hab)) hcast
  have hmean :
      (independent p).expect (weightedSum w (fun _ => f)) =
        ∑ i, q.prob i * f i := by
    rw [ProbabilityInterfaces.independent_weighted_expectation]
    simp [p, w, nsmul_eq_mul, hcast.ne', FinDist.expect]
  have hsample (idx : Fin M → Fin m) :
      weightedSum w (fun _ => f) idx = (∑ j, f (idx j)) / (M : ℝ) := by
    rw [weightedSum, div_eq_mul_inv, mul_comm, Finset.mul_sum]
  have ht := independent_weighted_hoeffding p w (fun _ => f)
    (fun _ => a) (fun _ => b) u (fun _ => hab.le) (fun _ => hf) hu hpos
  rw [hmean, hwidth] at ht
  have hexp : -2 * u ^ 2 / ((b - a) ^ 2 / (M : ℝ)) =
      -2 * (M : ℝ) * u ^ 2 / (b - a) ^ 2 := by
    rw [div_div_eq_mul_div]
    ring
  rw [hexp] at ht
  rw [iid_product_prob_eq_event_mass]
  refine (eventMass_mono (independent p) _ _ ?_).trans ht
  intro idx hi
  rw [hsample, abs_sub_comm]
  exact hi.le

/-- A product batch controls the true Gibbs-weighted trace mean and the cost mean jointly.
The trace input has coordinatewise bias at most `ν`. The cost interval `[0,R]` is explicit,
and its empirical tolerance is `R * κ`. The inequality bounds the mass of the complement
of the joint event. -/
theorem trace_and_cost_bad_mass {m M : ℕ} (q : FinDist (Fin m))
    (b e traceValue : Fin m → ℝ) (R κ ν : ℝ)
    (hM : 0 < M) (hR : 0 < R) (hκ : 0 < κ) (hν : 0 ≤ ν)
    (hb : ∀ i, b i ∈ Set.Icc 0 R) (htrace : ∀ i, |traceValue i| ≤ 1)
    (he : ∀ i, |traceValue i - e i| ≤ ν) :
    iidProductProb (M := M) q.prob (fun idx =>
      ¬ (|(∑ i, q.prob i * traceValue i) - (∑ j, e (idx j)) / (M : ℝ)| ≤ κ + ν ∧
        |(∑ i, q.prob i * b i) - (∑ j, b (idx j)) / (M : ℝ)| ≤ R * κ)) ≤
      2 * Real.exp (-2 * (M : ℝ) * κ ^ 2 / (2 + 2 * ν) ^ 2) +
        2 * Real.exp (-2 * (M : ℝ) * κ ^ 2) := by
  have he' (i : Fin m) : e i ∈ Set.Icc (-1 - ν) (1 + ν) := by
    have ht := abs_le.mp (htrace i)
    have hd := abs_le.mp (he i)
    exact ⟨by linarith, by linarith⟩
  have hbias :
      |(∑ i, q.prob i * traceValue i) - (∑ i, q.prob i * e i)| ≤ ν := by
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul, abs_of_nonneg (q.nonneg _)]
    calc
      (∑ i, q.prob i * |traceValue i - e i|) ≤ ∑ i, q.prob i * ν :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i) (q.nonneg i)
      _ = ν := by rw [← Finset.sum_mul, q.sum_one, one_mul]
  have ht := empirical_mean_tail (M := M) q e (-1 - ν) (1 + ν) κ hM
    (by linarith) hκ he'
  have hc := empirical_mean_tail (M := M) q b 0 R (R * κ) hM hR (mul_pos hR hκ) hb
  rw [show 1 + ν - (-1 - ν) = 2 + 2 * ν by ring] at ht
  have hexp : -2 * (M : ℝ) * (R * κ) ^ 2 / (R - 0) ^ 2 =
      -2 * (M : ℝ) * κ ^ 2 := by
    field_simp [hR.ne']
    ring
  rw [hexp] at hc
  refine (iid_product_prob_mono q _ _ ?_).trans
    ((iid_product_prob_or_le q _ _).trans (add_le_add ht hc))
  intro idx hbad
  by_cases hc' : R * κ < |(∑ i, q.prob i * b i) - (∑ j, b (idx j)) / (M : ℝ)|
  · exact Or.inr hc'
  · apply Or.inl
    by_contra! ht'
    apply hbad
    refine ⟨?_, le_of_not_gt hc'⟩
    have htri := abs_sub_le
      (∑ i, q.prob i * traceValue i) (∑ i, q.prob i * e i)
      ((∑ j, e (idx j)) / (M : ℝ))
    linarith

/-- The finite test in Algorithm 10, using the measured objective `cEstimate`
and a positive candidate mass `s`. -/
def AcceptsCandidate {m M : ℕ} (b e : Fin m → ℝ)
    (idx : Fin M → Fin m) (cEstimate α R κ ν s : ℝ) : Prop :=
  cEstimate / s - (κ + ν) ≤ (∑ j, e (idx j)) / (M : ℝ) ∧
  (∑ j, b (idx j)) / (M : ℝ) ≤ α / s + R * (κ + ν)

/-- A candidate of mass `s ≤ α` accepted by the sampled test satisfies the width and
separation bounds on the joint concentration event. The measured objective contributes
its own additive error `νc`, outside the trace slack multiplied by `α`. -/
theorem accepted_candidate_bounds {m M : ℕ} (q : FinDist (Fin m))
    (b e traceValue : Fin m → ℝ) (c cEstimate α R κ ν νc s : ℝ)
    (hs : 0 < s) (hgrid : s ≤ α) (hR : 0 ≤ R) (hκ : 0 ≤ κ) (hν : 0 ≤ ν)
    (hc : c - νc ≤ cEstimate) (idx : Fin M → Fin m)
    (ha : AcceptsCandidate b e idx cEstimate α R κ ν s)
    (htrace : |(∑ i, q.prob i * traceValue i) - (∑ j, e (idx j)) / (M : ℝ)| ≤ κ + ν)
    (hcost : |(∑ i, q.prob i * b i) - (∑ j, b (idx j)) / (M : ℝ)| ≤ R * κ) :
    (∑ i, b i * (s * q.prob i)) ≤ α * (1 + 2 * R * (κ + ν)) ∧
    c - νc - 2 * α * (κ + ν) ≤ ∑ i, (s * q.prob i) * traceValue i := by
  have hcostMean :
      (∑ i, q.prob i * b i) ≤ α / s + 2 * R * (κ + ν) := by
    have h₁ := (abs_le.mp hcost).2
    have h₂ := ha.2
    linarith [mul_nonneg hR hν]
  have htraceMean :
      cEstimate / s - 2 * (κ + ν) ≤ ∑ i, q.prob i * traceValue i := by
    linarith [(abs_le.mp htrace).1, ha.1]
  have hwidth := mul_le_mul_of_nonneg_left hcostMean hs.le
  have hsep := mul_le_mul_of_nonneg_left htraceMean hs.le
  rw [mul_add, mul_div_cancel₀ _ hs.ne'] at hwidth
  rw [mul_sub, mul_div_cancel₀ _ hs.ne'] at hsep
  have hwidthSlack := mul_le_mul_of_nonneg_right hgrid
    (by positivity : 0 ≤ 2 * R * (κ + ν))
  have hsepSlack := mul_le_mul_of_nonneg_right hgrid
    (by positivity : 0 ≤ 2 * (κ + ν))
  constructor
  · rw [show (∑ i, b i * (s * q.prob i)) = s * ∑ i, q.prob i * b i by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring]
    linarith
  · rw [show (∑ i, (s * q.prob i) * traceValue i) = s * ∑ i, q.prob i * traceValue i by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring]
    linarith

/-- A candidate that passes the empirical test and violates at least one true slack bound. -/
def FalseAcceptsCandidate {m M : ℕ} (q : FinDist (Fin m))
    (b e traceValue : Fin m → ℝ) (idx : Fin M → Fin m)
    (c cEstimate α R κ ν νc s : ℝ) : Prop :=
  AcceptsCandidate b e idx cEstimate α R κ ν s ∧
    ¬ ((∑ i, b i * (s * q.prob i)) ≤ α * (1 + 2 * R * (κ + ν)) ∧
      c - νc - 2 * α * (κ + ν) ≤ ∑ i, (s * q.prob i) * traceValue i)

/-- An independent batch gives an explicit upper bound on the probability that the sampled
test accepts a candidate violating either slack inequality. -/
theorem false_accept_mass {m M : ℕ} (q : FinDist (Fin m))
    (b e traceValue : Fin m → ℝ) (c cEstimate α R κ ν νc s : ℝ)
    (hM : 0 < M) (hs : 0 < s) (hgrid : s ≤ α) (hR : 0 < R)
    (hκ : 0 < κ) (hν : 0 ≤ ν) (hc : c - νc ≤ cEstimate)
    (hb : ∀ i, b i ∈ Set.Icc 0 R) (htrace : ∀ i, |traceValue i| ≤ 1)
    (he : ∀ i, |traceValue i - e i| ≤ ν) :
    iidProductProb (M := M) q.prob (fun idx =>
      FalseAcceptsCandidate q b e traceValue idx c cEstimate α R κ ν νc s) ≤
      2 * Real.exp (-2 * (M : ℝ) * κ ^ 2 / (2 + 2 * ν) ^ 2) +
        2 * Real.exp (-2 * (M : ℝ) * κ ^ 2) := by
  have h := trace_and_cost_bad_mass (M := M) q b e traceValue R κ ν hM hR hκ hν hb htrace he
  refine (iid_product_prob_mono q _ _ ?_).trans h
  intro idx hbad hgood
  exact hbad.2 (accepted_candidate_bounds q b e traceValue c cEstimate α R κ ν νc s
    hs hgrid hR.le hκ.le hν hc idx hbad.1 hgood.1 hgood.2)

/-- The probability that some cell of the finite candidate grid accepts an invalid vector
is bounded by the number of tested cells times the one-cell bound. The record law is the
product over cells of the independent Gibbs-index batches. -/
theorem grid_false_accept_mass {m M K : ℕ} (q : Fin K → FinDist (Fin m))
    (b e traceValue : Fin m → ℝ) (c cEstimate α R κ ν νc : ℝ) (s : Fin K → ℝ)
    (hM : 0 < M) (hs : ∀ k, 0 < s k) (hgrid : ∀ k, s k ≤ α) (hR : 0 < R)
    (hκ : 0 < κ) (hν : 0 ≤ ν) (hc : c - νc ≤ cEstimate)
    (hb : ∀ i, b i ∈ Set.Icc 0 R) (htrace : ∀ i, |traceValue i| ≤ 1)
    (he : ∀ i, |traceValue i - e i| ≤ ν) :
    eventMass (independent (fun k : Fin K => independent (fun _ : Fin M => q k)))
        (fun record => ∃ k, FalseAcceptsCandidate (q k) b e traceValue (record k)
          c cEstimate α R κ ν νc (s k)) ≤
      (K : ℝ) * (2 * Real.exp (-2 * (M : ℝ) * κ ^ 2 / (2 + 2 * ν) ^ 2) +
        2 * Real.exp (-2 * (M : ℝ) * κ ^ 2)) := by
  let p : Fin K → FinDist (Fin M → Fin m) :=
    fun k => independent (fun _ : Fin M => q k)
  let indicator (k : Fin K) (idx : Fin M → Fin m) : ℝ :=
    if FalseAcceptsCandidate (q k) b e traceValue idx c cEstimate α R κ ν νc (s k)
    then 1 else 0
  have hindicator (k : Fin K) : (p k).expect (indicator k) =
      iidProductProb (M := M) (q k).prob (fun idx => FalseAcceptsCandidate (q k) b e traceValue idx
        c cEstimate α R κ ν νc (s k)) := by
    unfold FinDist.expect iidProductProb
    apply Finset.sum_congr rfl
    intro idx _
    unfold indicator
    split_ifs <;> simp [p, independent]
  have hsum :
      eventMass (independent p) (fun record => ∃ k, FalseAcceptsCandidate (q k)
        b e traceValue (record k) c cEstimate α R κ ν νc (s k)) ≤
        (independent p).expect (fun record => ∑ k, indicator k (record k)) := by
    simp only [eventMass, Finset.sum_filter, FinDist.expect]
    apply Finset.sum_le_sum
    intro record _
    split_ifs with h
    · obtain ⟨k, hk⟩ := h
      have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin K)), 0 ≤ indicator j (record j) := by
        intro j _
        unfold indicator
        split_ifs <;> positivity
      have hle := Finset.single_le_sum hnonneg (Finset.mem_univ k)
      have hkone : indicator k (record k) = 1 := by simp [indicator, hk]
      rw [hkone] at hle
      simpa using mul_le_mul_of_nonneg_left hle ((independent p).nonneg record)
    · apply mul_nonneg ((independent p).nonneg record)
      apply Finset.sum_nonneg
      intro k _
      unfold indicator
      split_ifs <;> positivity
  refine hsum.trans ?_
  rw [expect_sum]
  simp_rw [independent_expect_coord p, hindicator]
  calc
    _ ≤ ∑ _ : Fin K, (2 * Real.exp (-2 * (M : ℝ) * κ ^ 2 / (2 + 2 * ν) ^ 2) +
        2 * Real.exp (-2 * (M : ℝ) * κ ^ 2)) := by
      apply Finset.sum_le_sum
      intro k _
      exact false_accept_mass (q k) b e traceValue c cEstimate α R κ ν νc (s k)
        hM (hs k) (hgrid k) hR hκ hν hc hb htrace he
    _ = _ := by simp [nsmul_eq_mul, mul_add]

end Qatlib.Papers.SDPBrandao16.MainResults.Sampling
