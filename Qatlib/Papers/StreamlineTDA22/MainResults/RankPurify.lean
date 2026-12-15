/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-!
# Postselecting a purified uniform label register

[StreamlineTDA22], Theorem 2 and Appendix B.2 use the purification of the
maximally mixed state on the available simplices. In a basis that diagonalizes
the selected subspace, the projection probability counts the accepted labels.
-/

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath
open scoped BigOperators

namespace Qatlib.Papers.StreamlineTDA22.MainResults

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Copying the label of a uniform superposition into a reference register
gives the purification of the maximally mixed state on the chosen labels. -/
noncomputable def labelPurify (labels : Finset I) : QState (I × I) :=
  fun p => if p.1 ∈ labels ∧ p.1 = p.2 then (Real.sqrt (labels.card : ℝ) : ℂ)⁻¹ else 0

/-- The projected register has probability equal to the accepted dimension
divided by the purification dimension, giving the two rank ratios in
[StreamlineTDA22], Eqs. (25)–(26) in an adapted basis. -/
theorem label_rank_prob (labels marks : Finset I) :
    MeasureProb (labelPurify labels) (marks.product Finset.univ) =
      ((labels ∩ marks).card : ℝ) / (labels.card : ℝ) := by
  unfold MeasureProb
  rw [Finset.product_eq_sprod, Finset.sum_product marks (Finset.univ : Finset I) (BornProb (labelPurify labels))]
  have hw (i : I) :
      (∑ j : I, BornProb (labelPurify labels) (i, j)) =
        if i ∈ labels then (labels.card : ℝ)⁻¹ else 0 := by
    rw [Fintype.sum_eq_single i]
    · by_cases hi : i ∈ labels
      · simp [BornProb, labelPurify, hi]
      · simp [BornProb, labelPurify, hi]
    · intro j hji
      simp [BornProb, labelPurify, Ne.symm hji]
  simp_rw [hw]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  congr 1
  have hset : marks.filter (fun i => i ∈ labels) = labels ∩ marks := by
    ext i
    simp [and_comm]
  rw [hset]

/-- The two-register purification is a normalized quantum state whenever
the purified label set is nonempty. -/
theorem label_norm (labels : Finset I) (hne : labels.Nonempty) :
    Normalized (labelPurify labels) := by
  have hcard : (labels.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hne
  have h := label_rank_prob labels Finset.univ
  change MeasureProb (labelPurify labels) Finset.univ = 1
  simpa [hcard] using h

end Qatlib.Papers.StreamlineTDA22.MainResults
