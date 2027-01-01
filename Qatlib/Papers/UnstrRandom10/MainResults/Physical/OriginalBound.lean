/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.OriginalRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Probability of the original row certificate at the critical point

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}


namespace PageEleven

open EndBand

open scoped Topology

/-- The exact trial is positive and verifies the lower bound before
minimizing over all rows or passing to the spectral conclusion. -/
def Valid (π : Equiv.Perm (Bits n)) :=
  1 < coefficient n*n ∧ ∀ x, 0 < state π x ∧
    (1-critical n)/2*(n-(n:ℝ)^(3/4:ℝ)) ≤
      (model π (critical n) *ᵥ state π) x / state π x

/-- Exact pointwise certificate except on the same small exceptional set. -/
theorem valid (hn : 0 < n) (hs : fraction n ≤ 1/6) (hπ : ¬largeBasin n π) :
    Valid π := by
  have hu := larger hn hs
  refine ⟨hu,fun x => ?_⟩
  have hv : 0 < state π x := test_pos _ _ (by linarith) one_pos x
  refine ⟨hv,(le_div_iff₀ hv).mpr ?_⟩
  rw [← fourth_identity hn]
  exact original_rows hn hs hπ x

/-- Lemma 3 with the published amplitude λn from page eleven. -/
theorem by_original_trial :
    Tendsto (fun n => chance (fun π : Equiv.Perm (Bits n) => Valid π ∧ highPoint π))
      atTop (𝓝 1) := by
  apply high_probability (B := largeBasin) crowd_vanish
  filter_upwards [fraction_limit.eventually (gt_mem_nhds (show (0:ℝ) < 1/6 by norm_num)),
    eventually_gt_atTop 0] with n hs hn
  intro π hπ
  have ht := valid hn hs.le hπ
  refine ⟨ht,?_⟩
  exact pointwise (u := state π) (show critical n ≤ 1 by unfold critical;linarith)
    (fun x => (ht.2 x).1) (fun x => (le_div_iff₀ (ht.2 x).1).mp (ht.2 x).2)

end PageEleven

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
