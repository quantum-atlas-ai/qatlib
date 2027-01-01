/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.RowTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The single-point estimate and Theorem 1 under the uniform permutation law

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}


open scoped Topology

/-- Deterministic version of Lemma 3 outside the exceptional event. -/
theorem point_test (hn : 0 < n) (hs : fraction n ≤ 1/6) (hπ : ¬largeBasin n π) :
    highPoint π := by
  have ht := fraction_pos hn
  have h : ∀ x, 0 < criticalTest π x :=
    test_pos _ π (by norm_num) (by positivity)
  have he := pointwise (show critical n ≤ 1 by unfold critical; linarith) h
    (critical_rows hn hs hπ)
  rw [fourth_identity hn] at he
  exact he

/-- Lemma 3 at exactly s⋆=1/2+n^(−1/4), including the stated power loss. -/
theorem lemma_three : Tendsto
    (fun n => chance (fun π : Equiv.Perm (Bits n) => highPoint π)) atTop (𝓝 1) := by
  apply high_probability (B := largeBasin) crowd_vanish
  filter_upwards [fraction_limit.eventually (gt_mem_nhds (show (0:ℝ) < 1/6 by norm_num)),
    eventually_gt_atTop 0] with n hs hn
  exact fun _ hπ => point_test hn hs.le hπ

/-- Theorem 1. The first estimate holds on every input. A single draw
controls the lower side throughout the interval, with probability tending to one. -/
theorem theorem_one :
    (∀ (n : ℕ), 0 < n → ∀ (π : Equiv.Perm (Bits n)) (s : ℝ),
      energy π s/n ≤ tent s) ∧
    Tendsto (fun n => chance (fun π : Equiv.Perm (Bits n) => lowerPath π))
      atTop (𝓝 1) := by
  refine ⟨fun _ hn π => upper_energy π hn,?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lemma_three tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => chance_one _)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact chance_mono fun _ hp => path_of_point hn hp

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
