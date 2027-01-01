/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Doubling.Mean
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Relative quantum counting with confidence chosen before the data
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Doubling

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Adaptive

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.PreparedRelativeAeAdaptiveLaw


open Filter Topology

/-- The budget tends to zero even with the fixed single-sample schedule. -/
theorem risk_zero : Tendsto risk atTop (𝓝 0) := by
  have h₁ := (tendsto_pow_const_div_const_pow_of_one_lt 1
    (by norm_num : 1 < (2:ℝ))).const_mul 3
  have h₂ := (tendsto_pow_const_div_const_pow_of_one_lt 0
    (by norm_num : 1 < (2:ℝ))).const_mul 7
  convert h₁.add h₂ using 1
  · ext n
    simp only [risk,pow_one,pow_zero]
    ring
  · norm_num

/-- A single integer parameter works for all table sizes and all counts. -/
theorem calibrate (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℕ, 4*max 4 c ≤ ((2^r:ℕ):ℝ) ∧ risk r ≤ δ := by
  have hp := (tendsto_pow_atTop_atTop_of_one_lt
    (show (1:ℝ) < 2 by norm_num)).eventually (eventually_ge_atTop (4*max 4 c))
  have hr := risk_zero.eventually (gt_mem_nhds hδ)
  obtain ⟨r,hk,he⟩ := (hp.and hr).exists
  exact ⟨r,by exact_mod_cast hk,le_of_lt he⟩

/-- A cap on the requested accuracy parameter lets the same result apply
to loose accuracy factors as well. -/
theorem relax {c d : ℝ} (hc : 0 < c) (hd : c ≤ d) {L m : ℕ} :
    byTime N t d m L ⊆ byTime N t c m L := by
  have hp : factor d ≤ factor c := by
    have : 0 < d := hc.trans_le hd
    unfold factor
    gcongr
  rintro p h
  obtain ⟨_,ha,hb,hl,hu⟩ := Finset.mem_filter.mp h
  have hr : 0 ≤ report N p := by
    cases p with
    | none => exact le_rfl
    | some p => exact nonnegative _ _
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hb,
    hl.trans (mul_le_mul_of_nonneg_right hp hr),
    hu.trans (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _))⟩

/-- Choose k from the requested factor and failure probability only.
At each stage we double P and measure once. Stop at the first folded bin
at least k², or time out at the count-independent cap. Both expected
charges include every unsuccessful run. -/
theorem relative_count {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∃ k : ℕ, 16 ≤ k ∧
      ∀ (N : ℕ) (hN : 0 < N) (S : Finset (Fin N)), 0 < S.card →
        let D := program hN S k (cap N k)
        1-δ ≤ (∑ p ∈ byTime N S.card c (fine N S.card k+1) (cap N k), D.prob p) ∧
        (∑ p, D.prob p * (lookups p:ℝ)) < 48*(k:ℝ)^2 * scale N S.card ∧
        (∑ p, D.prob p * (gates p:ℝ)) < 240*(k:ℝ)^2 * scale N S.card := by
  obtain ⟨r,hr,he⟩ := calibrate c hδ
  let k : ℕ := 2^r
  have hl : 16 ≤ k := by
    exact_mod_cast (show (16:ℝ) ≤ ((2^r:ℕ):ℝ) by linarith only [hr,le_max_left (4:ℝ) c])
  refine ⟨k,hl,?_⟩
  intro N hN S hs
  refine ⟨?_,expected_costs hN S k hl hs⟩
  refine (sub_le_sub_left he 1).trans ((confidence hN S hs (le_max_left 4 c) hr rfl).trans ?_)
  exact Finset.sum_le_sum_of_subset_of_nonneg (relax hc (le_max_right 4 c))
    (fun _ _ _ => (program hN S k (cap N k)).nonneg _)

end Qatlib.Papers.QSearchBoyer96.MainResults.Doubling
