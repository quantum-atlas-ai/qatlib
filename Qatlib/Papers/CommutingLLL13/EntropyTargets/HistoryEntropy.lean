/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QuantumInfo.ClassicalInfo.Entropy
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum

@[expose] public section

/-! # The entropy of a history grouped by its failure count

[SattathArad2015], §2 ([arXiv v1](https://arxiv.org/html/1310.7766v1#S2)).
Conditioning on the failure count splits history entropy into count entropy
and the average normalized entropy of each fiber. A zero-mass fiber
contributes zero. Counts from zero through T have at most T+1 outcomes.
-/

namespace Qatlib.Papers.CommutingLLL13.EntropyTargets

open scoped BigOperators

variable {A C : Type*} [Fintype A] [Fintype C] [DecidableEq C]

/-- The finite sum of the Shannon terms in bits. -/
noncomputable def entropyBits (mass : A → ℝ) : ℝ :=
  (∑ a, Real.negMulLog (mass a)) / Real.log 2

/-- Total mass of the histories with a particular count. -/
noncomputable def countMass (count : A → C) (mass : A → ℝ) (c : C) : ℝ :=
  ∑ a : {a // count a = c}, mass a.val

/-- Entropy of the normalized masses of the histories in one count fiber. -/
noncomputable def countConditionalEntropy (count : A → C) (mass : A → ℝ) (c : C) : ℝ :=
  entropyBits (fun a : {a // count a = c} => mass a.val / countMass count mass c)

/-- Separate the entropy of the total mass from that of the normalized masses.
If the total vanishes, nonnegativity forces every mass to vanish. -/
theorem entropy_bits_normalize (mass : A → ℝ) (hm : ∀ a, 0 ≤ mass a) :
    entropyBits mass = Real.negMulLog (∑ a, mass a) / Real.log 2 +
      (∑ a, mass a) * entropyBits (fun a => mass a / (∑ b, mass b)) := by
  let total : ℝ := ∑ a, mass a
  unfold entropyBits
  rw [← mul_div_assoc, ← add_div]
  apply congrArg (fun x : ℝ => x / Real.log 2)
  change (∑ a, Real.negMulLog (mass a)) =
    Real.negMulLog total + total * ∑ a, Real.negMulLog (mass a / total)
  by_cases htotal : total = 0
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hm a)).mp htotal
    simp [htotal, fun a => hz a (Finset.mem_univ a)]
  · calc
      (∑ a, Real.negMulLog (mass a)) =
          ∑ a, ((mass a / total) * Real.negMulLog total +
            total * Real.negMulLog (mass a / total)) := by
        apply Finset.sum_congr rfl
        intro a _
        have ha : total * (mass a / total) = mass a := by
          rw [mul_comm, div_mul_cancel₀ _ htotal]
        simpa only [ha] using Real.negMulLog_mul total (mass a / total)
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div]
        change (total / total) * Real.negMulLog total +
          _ = _
        rw [div_self htotal, one_mul]

/-- The source failure-count entropy chain rule, including zero-probability fibers. -/
theorem history_entropy_by_failure_count (count : A → C) (mass : A → ℝ)
    (hm : ∀ a, 0 ≤ mass a) :
    entropyBits mass = entropyBits (countMass count mass) +
      ∑ c, countMass count mass c * countConditionalEntropy count mass c := by
  calc
    entropyBits mass = ∑ c, entropyBits (fun a : {a // count a = c} => mass a.val) := by
      unfold entropyBits
      rw [← Finset.sum_div]
      exact congrArg (fun x : ℝ => x / Real.log 2)
        (Fintype.sum_fiberwise count (fun a => Real.negMulLog (mass a))).symm
    _ = ∑ c, (Real.negMulLog (countMass count mass c) / Real.log 2 +
        countMass count mass c * countConditionalEntropy count mass c) := by
      apply Finset.sum_congr rfl
      intro c _
      exact entropy_bits_normalize (fun a : {a // count a = c} => mass a.val) (fun a => hm a.val)
    _ = _ := by rw [Finset.sum_add_distrib]; simp only [entropyBits, Finset.sum_div]

/-- The corrected cardinality bound for a failure count in the inclusive range from zero to T. -/
theorem failure_count_entropy_bits_le (T : ℕ) (p : ProbDistribution (Fin (T + 1))) :
    entropyBits (fun c => (p.prob c : ℝ)) ≤ Real.log ((T : ℝ) + 1) / Real.log 2 := by
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  simpa [Hₛ, H₁, Real.negMulLog] using Hₛ_le_log_d p

end Qatlib.Papers.CommutingLLL13.EntropyTargets
