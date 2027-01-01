/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Symmetry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Optimal finite one-query search under hidden relabeling

The reference is [Grover2005], [arXiv:quant-ph/0503205v1](https://arxiv.org/abs/quant-ph/0503205v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QuantumSearch05.MainResults.Recovery

open Finset
namespace ClassicalPick
variable {I : Type} [Fintype I] [DecidableEq I]

/-- A deterministic query and the two possible return labels.
Randomness can be sampled before choosing this triple. -/
structure Choice (I : Type) where
  probe : I
  afterMiss : I
  afterHit : I

omit [Fintype I] in
/-- The algorithm knows its result bit but not the relabeling σ. -/
def risk (U : Finset I) (σ : Equiv.Perm I) (d : Choice I) : ℝ :=
  let result := if σ d.probe ∈ U then d.afterMiss else d.afterHit
  if σ result ∈ U then 1 else 0

/-- A pair of distinct labels has mean miss probability equal to fresh sampling. -/
theorem off_diag (hn : 2 ≤ Fintype.card I) (U : Finset I) {x y : I} (h : x ≠ y) :
    weight U x y = Fintype.card (Equiv.Perm I)*fresh U := by
  have hh : (1:ℝ) < Fintype.card I := by exact_mod_cast (show 1 < Fintype.card I from hn)
  have hp := mul_pos (zero_lt_one.trans hh) (sub_pos.mpr hh)
  rw [fresh_eq,← mul_div_assoc,eq_div_iff hp.ne']
  linarith only [count U h]

/-- Returning the first label even on a miss cannot improve the average. -/
theorem diagonal (U : Finset I) (x y : I) : weight U x y ≤ weight U x x := by
  refine Finset.sum_le_sum fun σ _ => ?_
  unfold miss
  by_cases h : σ x ∈ U
  · simp [h]
    split <;> norm_num
  simp [h]

/-- For every deterministic strategy there is a lower bound over
the relabelings of any given unmarked set. -/
theorem lower (hn : 2 ≤ Fintype.card I) (U : Finset I) (d : Choice I) :
    Fintype.card (Equiv.Perm I)*fresh U ≤ ∑ σ, risk U σ d := by
  have hb : Fintype.card (Equiv.Perm I)*fresh U ≤ weight U d.probe d.afterMiss := by
    by_cases h : d.probe=d.afterMiss
    · have hs : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp hn
      obtain ⟨z,hz⟩ := exists_ne d.probe
      rw [← h,← off_diag hn U hz.symm]
      exact diagonal U _ _
    exact (off_diag hn U h).ge
  refine hb.trans (sum_le_sum fun σ _ => ?_)
  by_cases h : σ d.probe ∈ U
  · simp [miss,risk,h]
  simp [miss,risk,h]
  split <;> norm_num

/-- Query x, return x on a hit, and otherwise return the distinct y.
This achieves the average lower bound. -/
theorem attainable (hn : 2 ≤ Fintype.card I) (U : Finset I) {x y : I} (h : x ≠ y) :
    ∑ σ, risk U σ ⟨x,y,x⟩ = Fintype.card (Equiv.Perm I)*fresh U := by
  rw [← off_diag hn U h]
  refine sum_congr rfl fun σ _ => ?_
  by_cases he : σ x ∈ U <;> simp [risk,miss,he]

end ClassicalPick

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
