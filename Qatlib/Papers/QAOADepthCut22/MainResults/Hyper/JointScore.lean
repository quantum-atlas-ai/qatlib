/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.SignedPerformance
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Sampling and conditioning in Section 8.6

A performance limit for random instances concerns both the samples and
the measured bit strings. On the large-girth subevent the expected
fraction is fixed by Theorem 2. The joint upper tail must therefore
control any excess of this fraction, multiplied by the subevent mass.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sampling

open Circuit
open scoped Classical

variable {p k D : ℕ} (β γ : Fin p → ℝ)

/-- A finite law on nonempty signed instances at one size.
The weights need not be equal and the signs can depend on the instance. -/
structure Draw (k D : ℕ) where
  /-- Number of sites. -/
  sites : ℕ
  /-- Number of hyperedges minus one. -/
  last : ℕ
  /-- Number of possible outcomes of the instance draw. -/
  count : ℕ
  /-- Hyperedges for each outcome. -/
  edges : Fin count → Fin (last+1) → Finset (Fin sites)
  /-- Clause signs for each outcome. -/
  signs : Fin count → Fin (last+1) → Bool
  /-- Probability of drawing each instance. -/
  mass : Fin count → ℝ
  /-- Every probability is nonnegative. -/
  nonneg : ∀ i, 0 ≤ mass i
  /-- No instance mass is missing. -/
  total : ∑ i, mass i = 1
  /-- Every clause uses exactly k+1 sites. -/
  arity : ∀ i, uniform (edges i) k
  /-- Every vertex has degree D+1. -/
  degree : ∀ i, regular (edges i) D

variable (S : Draw k D)

/-- Probability, over a measurement of a fixed instance, of exceeding c. -/
def tail (i : Fin S.count) (c : ℝ) :=
  ∑ x, if c < score (S.edges i) (S.signs i) x / (S.last+1:ℕ) then
    probability β γ (cost (S.edges i) (S.signs i) D) x else 0

/-- The probability of measuring a fraction strictly above c under
the joint draw of an instance and an output string. -/
def joint (c : ℝ) := ∑ i, S.mass i * tail β γ S i c

/-- Probability of the large Berge girth condition at the requested depth. -/
def girthMass (p : ℕ) := ∑ i, if largeGirth (S.edges i) p then S.mass i else 0

/-- Scale from the coefficient to the fraction in Theorem 2. -/
def scale (k D : ℕ) : ℝ := Real.sqrt (((k:ℝ)+1) / (2 * D))

/-- Signed-clause target corresponding to a normalized coefficient B. -/
def target (k D : ℕ) (B : ℝ) := 1/2 + B * scale k D

/-- The conditional mean can exceed a nonnegative cutoff by at most
the probability of measuring a score above the cutoff. -/
theorem fraction_tail (i : Fin S.count) {c : ℝ} (hc : 0 ≤ c) :
    fraction (S.edges i) (S.signs i) D β γ ≤ c + tail β γ S i c := by
  let w := probability β γ (cost (S.edges i) (S.signs i) D)
  let f (x : Fin S.sites → Bool) := score (S.edges i) (S.signs i) x / ((S.last+1:ℕ):ℝ)
  have ht : ∑ x, w x = 1 := probability_total _ _ _
  have hs (x : Fin S.sites → Bool) : f x ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    rw [score_eq]
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have hm : fraction (S.edges i) (S.signs i) D β γ = ∑ x, w x * f x := by
    simp only [fraction, Fintype.card_fin, Finset.sum_div, mul_div_assoc, w, f]
  refine le_trans (b := (∑ x, w x * c) + tail β γ S i c) ?_ (by rw [← Finset.sum_mul, ht, one_mul])
  rw [hm, tail, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have hw : 0 ≤ w x := probability_nonneg _ _ _ _
  change w x * f x ≤ w x * c + if c < f x then w x else 0
  split
  · exact le_add_of_nonneg_of_le (mul_nonneg hw hc) (mul_le_of_le_one_right hw (hs x))
  · rename_i h
    rw [add_zero]
    exact mul_le_mul_of_nonneg_left (le_of_not_gt h) hw

variable [NeZero k]

/-- The common expected fraction on the high-girth samples. -/
theorem on_girth (hD : 0 < D) {i : Fin S.count} (hg : largeGirth (S.edges i) p) :
    fraction (S.edges i) (S.signs i) D β γ = target k D (finiteValue k β γ D).re := by
  have he := finite_formula (S.signs i) β γ (S.arity i) (S.degree i) hg hD
  rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by push_cast; rfl] at he
  simpa only [target,scale,Complex.ofReal_re,Complex.add_re,Complex.mul_re,Complex.ofReal_im,
    mul_zero,sub_zero] using congrArg Complex.re he

/-- Joint output tails bound the excess on every large-girth instance,
with its probability factor kept explicitly. -/
theorem excess_le_joint (hD : 0 < D) {c : ℝ} (hc : 0 ≤ c) :
    girthMass S p * (target k D (finiteValue k β γ D).re - c) ≤ joint β γ S c := by
  rw [girthMass, Finset.sum_mul, joint]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · rename_i hg
    apply mul_le_mul_of_nonneg_left _ (S.nonneg i)
    rw [← on_girth β γ S hD hg]
    exact sub_le_iff_le_add'.mpr (fraction_tail β γ S i hc)
  · rw [zero_mul]
    refine mul_nonneg (S.nonneg i) (Finset.sum_nonneg fun x _ => ?_)
    split
    · exact probability_nonneg _ _ _ _
    · exact le_rfl

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sampling
