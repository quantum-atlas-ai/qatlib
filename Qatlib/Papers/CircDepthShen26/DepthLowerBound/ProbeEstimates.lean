/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Receiver probabilities and separated probes

[ShenEtAl2026CircDepth], Lemmas 15 and 16
([arXiv v2](https://arxiv.org/abs/2610.01839v2)).
An orthogonal receiver projection has event probability given by the squared
Hilbert norm of its output. The first bound uses complete-output operator-norm
error and equality of the two receiver probabilities after simulation. The
second bound combines independent reference events and a norm comparison on
selected probes. The geometric construction of the causal cone and the XXZ
construction of the reference states are separate inputs to these estimates.
-/

public section

set_option autoImplicit false

namespace Qatlib.Papers.CircDepthShen26.DepthLowerBound

variable {D E : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- If the ideal vacuum has no receiver signal and the simulated vacuum and
source have the same receiver probability, a complete-output spectral-norm
error of `ε` bounds the ideal source's detection probability by `2ε`.
The receiver may act on the full output, including initialized ancillas. -/
theorem receiver_probability_le_of_causal_agreement
    (ideal simulator : D →L[ℂ] E) (receiver : E →L[ℂ] E)
    (vacuum source : D) (hv : ‖vacuum‖ = 1) (hs : ‖source‖ = 1)
    (hunit : ‖ideal source‖ = 1) (hreceiver : ‖receiver‖ ≤ 1)
    (hvzero : receiver (ideal vacuum) = 0)
    (hcausal : ‖receiver (simulator source)‖ = ‖receiver (simulator vacuum)‖)
    {ε : ℝ} (hsim : ‖simulator - ideal‖ ≤ ε) :
    ‖receiver (ideal source)‖ ^ 2 ≤ 2 * ε := by
  have herr (x : D) (hx : ‖x‖ = 1) :
      ‖receiver (simulator x) - receiver (ideal x)‖ ≤ ε := by
    rw [← map_sub]
    calc
      _ ≤ ‖receiver‖ * ‖(simulator - ideal) x‖ := receiver.le_opNorm _
      _ ≤ ‖(simulator - ideal) x‖ := mul_le_of_le_one_left (norm_nonneg _) hreceiver
      _ ≤ ‖simulator - ideal‖ * ‖x‖ := (simulator - ideal).le_opNorm _
      _ ≤ ε := by simpa [hx] using hsim
  have hsimSource : ‖receiver (simulator source)‖ ≤ ε := by
    rw [hcausal]
    simpa [hvzero] using herr vacuum hv
  have hsmall : ‖receiver (ideal source)‖ ≤ 2 * ε := by
    have h := norm_le_insert' (receiver (ideal source)) (receiver (simulator source))
    rw [norm_sub_rev] at h
    linarith [herr source hs]
  have hone : ‖receiver (ideal source)‖ ≤ 1 := by
    simpa [hunit] using (receiver.le_opNorm (ideal source)).trans (by
      simpa [hunit] using hreceiver)
  rw [pow_two]
  exact (mul_le_of_le_one_right (norm_nonneg _) hone).trans hsmall

/-- The increase in a receiver's detection probability between two states
of norm at most one is bounded by twice their Hilbert-space distance. -/
theorem receiver_probability_sub_le
    (receiver : E →L[ℂ] E) (hreceiver : ‖receiver‖ ≤ 1)
    (x y : E) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖receiver x‖ ^ 2 - ‖receiver y‖ ^ 2 ≤ 2 * ‖x - y‖ := by
  have hcontract (z : E) : ‖receiver z‖ ≤ ‖z‖ :=
    (receiver.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) hreceiver)
  have hdiff : ‖receiver x‖ - ‖receiver y‖ ≤ ‖x - y‖ := by
    refine (norm_sub_norm_le _ _).trans ?_
    rw [← map_sub]
    exact hcontract _
  calc
    _ = (‖receiver x‖ - ‖receiver y‖) * (‖receiver x‖ + ‖receiver y‖) := by ring
    _ ≤ ‖x - y‖ * (‖receiver x‖ + ‖receiver y‖) :=
      mul_le_mul_of_nonneg_right hdiff (add_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ 2 * ‖x - y‖ := by
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left (by linarith [hcontract x, hcontract y]) (norm_nonneg _)

/-- The uniform separated-probe error bound of Lemma 16. For each nonempty
initial segment of the probes, the reference probability of a union event
is bounded below by the complement of the independent failure probability.
The exact evolution satisfies the causal receiver bound, and its distance from
the reference state grows by at most `η` per selected probe. -/
theorem separated_probe_error_lower_bound
    (K : ℕ) (hK : 1 ≤ K) {p η ε : ℝ}
    (hp : 0 < p) (hpmax : p ≤ 1 / 4) (hη : η ≤ p / 100)
    (receiver : ℕ → E →L[ℂ] E) (evolved reference : ℕ → E)
    (hprobe : ∀ k, 1 ≤ k → k ≤ K →
      ‖receiver k‖ ≤ 1 ∧ ‖evolved k‖ ≤ 1 ∧ ‖reference k‖ ≤ 1 ∧
      ‖reference k - evolved k‖ ≤ (k : ℝ) * η ∧
      1 - (1 - p) ^ k ≤ ‖receiver k (reference k)‖ ^ 2 ∧
      ‖receiver k (evolved k)‖ ^ 2 ≤ 2 * ε) :
    (1 / 8 : ℝ) * min 1 ((K : ℝ) * p) ≤ ε := by
  let n := ⌊p⁻¹⌋₊
  let k := min K n
  have hinv : 0 ≤ p⁻¹ := inv_nonneg.mpr hp.le
  have hn : (n : ℝ) ≤ p⁻¹ := Nat.floor_le hinv
  have hn' : p⁻¹ < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hnp : (n : ℝ) * p ≤ 1 := by
    simpa [hp.ne'] using mul_le_mul_of_nonneg_right hn hp.le
  have hnp' : 1 - p < (n : ℝ) * p := by
    have h := mul_lt_mul_of_pos_right hn' hp
    rw [inv_mul_cancel₀ hp.ne', add_mul, one_mul] at h
    linarith
  have hnpos : 1 ≤ n := by
    by_contra! h
    have : n = 0 := Nat.eq_zero_of_le_zero (by omega)
    simp [this] at hnp'
    linarith
  obtain ⟨hr, he, href, hclose, hindep, hcausal⟩ :=
    hprobe k (le_min hK hnpos) (min_le_left _ _)
  let u : ℝ := (k : ℝ) * p
  have hu₀ : 0 ≤ u := mul_nonneg (Nat.cast_nonneg _) hp.le
  have hu₁ : u ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right K n) hp.le).trans hnp
  have huscale : (3 / 4 : ℝ) * min 1 ((K : ℝ) * p) ≤ u := by
    by_cases hKn : K ≤ n
    · have hk : k = K := min_eq_left hKn
      rw [show u = (K : ℝ) * p by simp [u, hk]]
      have hm := min_le_right (1 : ℝ) ((K : ℝ) * p)
      nlinarith [mul_nonneg (Nat.cast_nonneg K) hp.le]
    · have hk : k = n := min_eq_right (by omega)
      rw [show u = (n : ℝ) * p by simp [u, hk]]
      linarith [min_le_left (1 : ℝ) ((K : ℝ) * p)]
  have hfail : (1 - p) ^ k ≤ Real.exp (-u) := by
    rw [show -u = (k : ℝ) * (-p) by simp [u], Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) _
  have hunion : u / 2 ≤ 1 - Real.exp (-u) := by
    have h := Real.add_one_le_exp u
    rw [Real.exp_neg]
    have hpos : 0 < Real.exp u := Real.exp_pos _
    rw [show 1 - (Real.exp u)⁻¹ = (Real.exp u - 1) / Real.exp u by field_simp]
    apply (le_div_iff₀ hpos).2
    have hmul := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1 - u / 2 by linarith)
    nlinarith [mul_nonneg hu₀ (sub_nonneg.mpr hu₁)]
  have herr := receiver_probability_sub_le (receiver k) hr (reference k) (evolved k) href he
  have hηk : (k : ℝ) * η ≤ u / 100 := by
    simpa [u, mul_div_assoc] using mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg k)
  linarith

end Qatlib.Papers.CircDepthShen26.DepthLowerBound
