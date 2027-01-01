/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Doubling.Coarse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Confidence for literal single-sample doubling, uniform in the marked count
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Doubling

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Adaptive

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.PreparedRelativeAeAdaptiveLaw


/-- Failure guarantee when the integer folded-label threshold is 4^r. -/
def risk (r : ℕ) : ℝ := (3*(r:ℝ)+7)/(2:ℝ)^r

variable (hN : 0 < N) (S : Finset (Fin N)) {c : ℝ} {r j L : ℕ}

/-- This bound controls mistakes at all earlier stops and the probability
of still having no report, in the same law. -/
theorem uniform (hc : 4 ≤ c) (hk : 4*c ≤ k) (hr : k = 2^r)
    (hj : j < L) (hl : 8*(k:ℝ)^2 ≤ signal N S.card (adaptiveGrid j))
    (hu : signal N S.card (adaptiveGrid j) < 16*(k:ℝ)^2) :
    1 - risk r ≤ ∑ p ∈ byTime N S.card c (j+1) L, (program hN S k L).prob p := by
  have hv : 16 ≤ k := by exact_mod_cast (show (16:ℝ) ≤ k by linarith)
  have hw : reach hN S k (j+1) ≤ 1/(k:ℝ) := by
    rw [reach_step]
    exact (mul_le_of_le_one_left (delay_nonneg hN S k j) (reach_le hN S k j)).trans
      ((late hN S k j hv hl).trans (penalty_le k (by omega)))
  have hm : ∑ i ∈ Finset.range (j+1), reach hN S k i * mistake hN S k i c ≤
      (3*r+6:ℝ)/k :=
    (Finset.sum_le_sum fun i _ => mul_le_of_le_one_left
      (mistake_nonneg hN S k i c) (reach_le hN S k i)).trans
      (mistakes hN S k c hc hk hr hu)
  have he : 1/(k:ℝ) + (3*r+6:ℝ)/k = risk r := by
    rw [risk,hr,Nat.cast_pow,Nat.cast_ofNat]
    ring
  linarith only [failure hN S k c (show j+1 ≤ L from hj),hw,hm,he]

/-- The stage count supplied to the algorithm depends only on N and k. -/
theorem confidence (hs : 0 < S.card) (hc : 4 ≤ c) (hk : 4*c ≤ k) (hr : k = 2^r) :
    1 - risk r ≤
      ∑ p ∈ byTime N S.card c (fine N S.card k+1) (cap N k),
        (program hN S k (cap N k)).prob p := by
  have ht : S.card ≤ N := (Finset.card_le_univ S).trans_eq (Fintype.card_fin N)
  obtain ⟨hl,hu⟩ := fine_signal hs ht (by rw [hr];positivity : 0 < k)
  exact uniform hN S hc hk hr (covered N k hs) hl hu

/-- The success event fits the same order of queries as the expected
cost. The precision parameter k can be fixed before looking at the input. -/
theorem quick (hk : 0 < k) (hs : 0 < S.card) {p : Report L}
    (hp : p ∈ byTime N S.card c (fine N S.card k+1) L) :
    (lookups p:ℝ) < 32*(k:ℝ)^2 * scale N S.card ∧
    (gates p:ℝ) < 160*(k:ℝ)^2 * scale N S.card := by
  have ht : S.card ≤ N := (Finset.card_le_univ S).trans_eq (Fintype.card_fin N)
  have hq := (Finset.mem_filter.mp hp).2.2.1
  have hv : spent (fun i => adaptiveGrid i) p ≤
      2 * (adaptiveGrid (fine N S.card k):ℝ) := by
    refine (grid_sum (calls p)).trans ?_
    rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul,← adaptiveGrid_succ]
    exact Nat.cast_le.mpr (by unfold adaptiveGrid;gcongr)
  have hu := (fine_grid hs ht hk).2
  obtain ⟨ha,hb⟩ := charged L p
  constructor <;> linarith only [hv,hu,ha,hb]

end Qatlib.Papers.QSearchBoyer96.MainResults.Doubling
