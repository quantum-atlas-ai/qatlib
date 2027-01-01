/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Success
public import Qatlib.Papers.QAOAOrig14.MainResults.Optimization.Maximum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Finite success probability at the maximizing angles

Page 6 asks for one good measured string. The success event below
is existential over the actual record, so it also holds when the
largest observed score is kept.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] {p : ℕ}

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open FinDist

namespace Sampling

variable (C : Clauses V I) (β γ : Fin p → ℝ)

/-- Independent repetitions of the same circuit give complementary
success and failure events, including when the record is empty. -/
theorem records_partition (t : ℝ) (r : ℕ) :
    (law C β γ).probEvent (fun ω : Fin r → V → Bool => ∃ i, t ≤ C.cost (ω i)) +
      (law C β γ).probEvent (fun ω : Fin r → V → Bool => ∀ i, C.cost (ω i) < t) = 1 := by
  rw [probEvent,probEvent,Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib,
    ← (law C β γ).sum_probOf r]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : ∃ i, t ≤ C.cost (ω i)
  · have hn : ¬ ∀ i, C.cost (ω i) < t := by simpa using h
    simp [h,hn]
  · have hn : ∀ i, C.cost (ω i) < t := by simpa using h
    simp [h,hn]

/-- At most one in s records fails once the repetition count is at
least log(s) times (m+δ)/δ. -/
theorem success {δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s)
    {r : ℕ} (hr : Real.log s * (Fintype.card I + δ) / δ ≤ r) :
    1 - 1/s ≤ (law C β γ).probEvent (fun ω : Fin r → V → Bool =>
      ∃ i, C.mean β γ - δ ≤ C.cost (ω i)) := by
  have hp : 0 < (Fintype.card I : ℝ) + δ := by positivity
  have ht : Real.log s ≤ (r:ℝ) * (δ / (Fintype.card I + δ)) := by
    rw [← mul_div_assoc,le_div_iff₀ hp]
    exact (div_le_iff₀ hδ).mp hr
  have h : (law C β γ).probEvent (fun ω : Fin r → V → Bool =>
      ∀ i, C.cost (ω i) < C.mean β γ - δ) ≤ 1/s := by
    refine (miss_after C β γ r hδ).trans ?_
    rw [neg_mul,one_div,← Real.exp_log hs,← Real.exp_neg]
    exact Real.exp_le_exp.mpr (neg_le_neg ht)
  linarith only [h,records_partition C β γ (C.mean β γ - δ) r]

open Optimization

/-- The explicit order m log m sample bound at any maximizing angles,
with probability at least 1−1/m of a string of value at least M_p−1. -/
theorem page_six {a : Angles p} (ha : objective C a = maximum C p)
    (hm : 0 < Fintype.card I) {r : ℕ}
    (hr : ⌈Real.log (Fintype.card I) * (Fintype.card I + 1)⌉₊ ≤ r) :
    1 - 1/(Fintype.card I : ℝ) ≤
      (law C a.1 a.2).probEvent (fun ω : Fin r → V → Bool =>
        ∃ i, maximum C p - 1 ≤ C.cost (ω i)) := by
  rw [← ha]
  exact success C a.1 a.2 (by norm_num : (0:ℝ) < 1) (by exact_mod_cast hm)
    (by rw [div_one]; exact (Nat.ceil_le.mp hr))

end Sampling

end Qatlib.Papers.QAOAOrig14.MainResults
