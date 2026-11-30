/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-!
# Entropy of a finite spectrum

The normalized spectrum and base-two partial entropies in
[GurEtAl2021SublinearEntropy], Section 2 and Lemma 2.
-/

@[expose] public section

namespace Qatlib.Concepts.SpectralEntropy.Spectrum

open scoped BigOperators

/-- A normalized list of eigenvalue weights, including zero eigenvalues. -/
structure EigenSpectrum (n : Nat) where
  value : Fin n → ℝ
  nonnegative : ∀ i, 0 ≤ value i
  total : ∑ i, value i = 1

/-- The number of strictly positive eigenvalues. -/
noncomputable def EigenSpectrum.supportRank {n : Nat} (spectrum : EigenSpectrum n) : Nat := by
  classical
  exact (Finset.univ.filter fun i => 0 < spectrum.value i).card

/-- A spectrum's support rank is at most its ambient dimension. -/
theorem support_rank_le_dimension {n : Nat} (spectrum : EigenSpectrum n) :
    spectrum.supportRank ≤ n := by
  classical
  unfold EigenSpectrum.supportRank
  simpa using (Finset.card_filter_le (s := Finset.univ)
    (p := fun i => 0 < spectrum.value i))

/-- A trace-one spectrum has nonempty support. -/
theorem support_rank_pos {n : Nat} (spectrum : EigenSpectrum n) :
    0 < spectrum.supportRank := by
  classical
  have existsPositive : ∃ i, 0 < spectrum.value i := by
    by_contra none
    have zero (i : Fin n) : spectrum.value i = 0 :=
      le_antisymm (le_of_not_gt fun positive => none ⟨i, positive⟩) (spectrum.nonnegative i)
    have impossible : (0 : ℝ) = 1 := by simpa [zero] using spectrum.total
    norm_num at impossible
  obtain ⟨i, positive⟩ := existsPositive
  exact Finset.card_pos.mpr ⟨i, by simp [positive]⟩

/-- The probability mass of a subset of spectral labels. -/
noncomputable def mass {n : Nat} (spectrum : EigenSpectrum n) (labels : Finset (Fin n)) : ℝ :=
  ∑ i ∈ labels, spectrum.value i

/-- Partial entropy in bits, with the zero-eigenvalue summand equal to zero. -/
noncomputable def partialEntropy {n : Nat} (spectrum : EigenSpectrum n)
    (labels : Finset (Fin n)) : ℝ :=
  ∑ i ∈ labels, spectrum.value i * (-Real.logb 2 (spectrum.value i))

/-- The total spectral entropy in bits. -/
noncomputable def entropy {n : Nat} (spectrum : EigenSpectrum n) : ℝ :=
  partialEntropy spectrum Finset.univ

/-- The lower bound in Lemma 2 for light spectral weight. -/
theorem light_entropy_lower {n : Nat} (spectrum : EigenSpectrum n) (light : Finset (Fin n))
    {β : ℝ} (lightBound : ∀ i ∈ light, spectrum.value i ≤ β) :
    mass spectrum light * (-Real.logb 2 β) ≤ partialEntropy spectrum light := by
  unfold mass partialEntropy
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i member
  by_cases zero : spectrum.value i = 0
  · simp [zero]
  · have positive : 0 < spectrum.value i :=
      lt_of_le_of_ne (spectrum.nonnegative i) (Ne.symm zero)
    have logBound : Real.logb 2 (spectrum.value i) ≤ Real.logb 2 β :=
      Real.logb_le_logb_of_le (by norm_num) positive (lightBound i member)
    exact mul_le_mul_of_nonneg_left (neg_le_neg logBound) (spectrum.nonnegative i)

end Qatlib.Concepts.SpectralEntropy.Spectrum
