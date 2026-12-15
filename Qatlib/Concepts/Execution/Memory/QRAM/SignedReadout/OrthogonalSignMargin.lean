/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Execution.Memory.QRAM.SignedReadout.Sampling
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.FinDistTV

/-!
# Signed contrasts from an empirical QRAM reference

The paired interference ports expose the signed amplitude times the empirical
reference amplitude. Opposite relative phases on two normalized flagged branches
give orthogonal states before the Hadamard. Their observed sign information
depends on the overlap with the empirical reference in the measured basis.
-/

@[expose] public section

namespace Qatlib.Concepts.QRAM.SignedReadout

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (tvDist)
open Qatlib.Concepts.QRAM.SignedReadout
open Qatlib.Foundations.PureStateMath (Inner QState inner_apply)
open Qatlib.Foundations.QramData.SquaredNormTree (Address)
open scoped BigOperators

/-- The two flags store their real amplitude vectors in orthogonal address sectors.
Changing the relative phase negates the flagged reference vector. -/
noncomputable def signedBranchState {I : Type*} (u v : I → ℝ) (neg : Bool) :
    QState (Bool × I) :=
  fun p => ((if p.1 then (if neg then -v p.2 else v p.2)
    else u p.2) / Real.sqrt 2 : ℝ)

/-- The two coherent relative signs are orthogonal for equally normalized branches. -/
theorem signed_branch_states_orthogonal {I : Type*} [Fintype I] (u v : I → ℝ)
    (hu : ∑ i, u i ^ 2 = 1) (hv : ∑ i, v i ^ 2 = 1) :
    Inner (signedBranchState u v false) (signedBranchState u v true) = 0 := by
  have htwo : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos (x : ℝ) : x / Real.sqrt 2 * (x / Real.sqrt 2) = x ^ 2 / 2 := by
    rw [← pow_two, div_pow, htwo]
  have hneg (x : ℝ) : x / Real.sqrt 2 * (-x / Real.sqrt 2) = -(x ^ 2 / 2) := by
    rw [neg_div, mul_neg, hpos]
  have htrue (i : I) :
      (starRingEnd ℂ) (signedBranchState u v false (true, i)) *
        signedBranchState u v true (true, i) = (-(v i ^ 2 / 2) : ℝ) := by
    change (starRingEnd ℂ) ((v i / Real.sqrt 2 : ℝ) : ℂ) *
      ((-v i / Real.sqrt 2 : ℝ) : ℂ) = _
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, hneg]
  have hfalse (i : I) :
      (starRingEnd ℂ) (signedBranchState u v false (false, i)) *
        signedBranchState u v true (false, i) = (u i ^ 2 / 2 : ℝ) := by
    change (starRingEnd ℂ) ((u i / Real.sqrt 2 : ℝ) : ℂ) *
      ((u i / Real.sqrt 2 : ℝ) : ℂ) = _
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, hpos]
  rw [inner_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [htrue, hfalse, ← Complex.ofReal_sum, ← Complex.ofReal_add,
    Finset.sum_neg_distrib, ← Finset.sum_div, hu, hv, neg_add_cancel, Complex.ofReal_zero]

/-- Flipping the target or flipping the reference produces the same relative sign
up to an overall minus sign. -/
theorem signed_branch_reverse_target {I : Type*} (u v : I → ℝ) :
    signedBranchState (-u) v false = -signedBranchState u v true := by
  funext p
  obtain ⟨b, i⟩ := p
  cases b <;> simp [signedBranchState, neg_div]

/-- The difference of measured port masses is the original real amplitude times the
root of its observed basis frequency. -/
theorem empirical_port_contrast {depth : ℕ} (state : Address depth → ℝ)
    (hState : ∑ i, state i ^ 2 = 1) (basis : List (Address depth)) (hBasis : basis ≠ [])
    (i : Address depth) :
    let law := interferenceSampleLaw state hState basis hBasis
    law.prob (false, i) - law.prob (true, i) = state i * Real.sqrt (frequency basis i) := by
  simp [interferenceSampleLaw, interferenceAmplitude, positiveAmplitude,
    reference_amplitude_eq_sqrt_frequency basis hBasis i]
  ring

/-- A contrast estimate with absolute error smaller than the signal magnitude recovers
the correct sign at any address of positive empirical frequency. -/
theorem sign_of_empirical_contrast {depth : ℕ} (state : Address depth → ℝ)
    (hState : ∑ i, state i ^ 2 = 1) (basis : List (Address depth)) (hBasis : basis ≠ [])
    (i : Address depth) (hi : 0 < frequency basis i) (estimate : ℝ)
    (herr : let law := interferenceSampleLaw state hState basis hBasis
      |estimate - (law.prob (false, i) - law.prob (true, i))| <
        |state i| * Real.sqrt (frequency basis i)) :
    (0 < estimate ↔ 0 < state i) ∧ (estimate < 0 ↔ state i < 0) := by
  dsimp only at herr
  rw [empirical_port_contrast state hState basis hBasis i] at herr
  obtain ⟨hl, hu⟩ := abs_lt.mp herr
  have hs := Real.sqrt_pos.mpr hi
  rcases lt_trichotomy (state i) 0 with h | h | h
  · rw [abs_of_neg h, neg_mul] at hl hu
    have he : estimate < 0 := by linarith
    simp [h, he, he.not_gt, h.not_gt]
  · exact False.elim ((not_lt_of_ge (abs_nonneg estimate)) (by simpa [h] using herr))
  · rw [abs_of_pos h] at hl hu
    have he : 0 < estimate := by linarith
    simp [h, he, he.not_gt, h.not_gt]

/-- Negating the real target keeps its squared norm. -/
theorem negated_target_normalized {depth : ℕ} {state : Address depth → ℝ}
    (hState : ∑ i, state i ^ 2 = 1) : ∑ i, (-state i) ^ 2 = 1 := by
  simpa only [neg_sq] using hState

/-- The full one-shot total variation between the two signs is exactly the
absolute empirical overlap. This quantifies sign loss on unobserved addresses. -/
theorem empirical_sign_total_variation {depth : ℕ} (state : Address depth → ℝ)
    (hState : ∑ i, state i ^ 2 = 1) (basis : List (Address depth)) (hBasis : basis ≠ []) :
    tvDist (interferenceSampleLaw state hState basis hBasis)
      (interferenceSampleLaw (-state) (negated_target_normalized hState) basis hBasis) =
        ∑ i, |state i| * Real.sqrt (frequency basis i) := by
  let p := interferenceSampleLaw state hState basis hBasis
  let q := interferenceSampleLaw (-state) (negated_target_normalized hState) basis hBasis
  have hq (b : Bool) (i : Address depth) : q.prob (b, i) = p.prob (!b, i) := by
    cases b <;> simp [p, q, interferenceSampleLaw, interferenceAmplitude, positiveAmplitude] <;> ring
  have hd (i : Address depth) : p.prob (false, i) - p.prob (true, i) =
      state i * Real.sqrt (frequency basis i) :=
    empirical_port_contrast state hState basis hBasis i
  have hpair (i : Address depth) :
      |p.prob (true, i) - q.prob (true, i)| + |p.prob (false, i) - q.prob (false, i)| =
        2 * (|state i| * Real.sqrt (frequency basis i)) := by
    rw [hq, hq]
    change |p.prob (true, i) - p.prob (false, i)| + |p.prob (false, i) - p.prob (true, i)| = _
    rw [abs_sub_comm (p.prob (true, i)), hd, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    ring
  change tvDist p q = _
  rw [tvDist, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  simp_rw [hpair, ← Finset.mul_sum]
  ring

/-- Disjoint target and empirical reference support makes the two signs
indistinguishable to this readout. -/
theorem empirical_sign_zero_variation_of_disjoint {depth : ℕ} (state : Address depth → ℝ)
    (hState : ∑ i, state i ^ 2 = 1) (basis : List (Address depth)) (hBasis : basis ≠ [])
    (hdisjoint : ∀ i, state i = 0 ∨ frequency basis i = 0) :
    tvDist (interferenceSampleLaw state hState basis hBasis)
      (interferenceSampleLaw (-state) (negated_target_normalized hState) basis hBasis) = 0 := by
  rw [empirical_sign_total_variation state hState basis hBasis]
  apply Finset.sum_eq_zero
  intro i _
  rcases hdisjoint i with h | h <;> simp [h]

end Qatlib.Concepts.QRAM.SignedReadout
