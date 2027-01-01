/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.Mask
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A bound for the marked site after random partitioning

There are N²/2 incident clauses. The expected number of active ones,
conditional on the marked site being greedy, is exactly N/2. The mask
moment bound preserves exponential decay for the actual experiment.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Holes

open PredicateFour.CSPFamily PredicateFour.Typicality Greedy Dependence

variable {V : Type} [DecidableEq V] {m h : ℕ}

/-- When j is greedy, an incident label is active precisely when
the corresponding auxiliary set is entirely frozen. -/
theorem at_greedy (R B : Fin m → Finset V) (j : V)
    (hs : ∀ i ∈ atVertex R j, R i = insert j (B i))
    (hj : ∀ i ∈ atVertex R j, j ∉ B i) {r : V → Bool} (hr : r j = true) :
    active R r j = frozen B (atVertex R j) r := by
  ext i
  constructor
  · intro hi
    have he := (Finset.mem_filter.mp hi).1
    refine Finset.mem_filter.mpr ⟨he,fun v hv => ?_⟩
    have hn : v ≠ j := by rintro hv'; exact hj i he (hv' ▸ hv)
    rw [active_bit R hi (by rw [hs i he];exact Finset.mem_insert_of_mem hv)]
    simp [hn]
  intro hi
  obtain ⟨he,hf⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨he,fun v hv => ?_⟩
  rw [hs i he] at hv
  rcases Finset.mem_insert.mp hv with rfl|hv
  · simp [hr]
  · have hn : v ≠ j := by rintro hv'; exact hj i he (hv' ▸ hv)
    simp [hn,hf v hv]

/-- The exponential envelope is positive for all possible counts. -/
theorem envelope_nonneg (hh : 3 ≤ h) (n : ℕ) : 0 ≤ envelope hh n :=
  add_nonneg (pow_nonneg (plus_nonneg hh) n)
    (mul_nonneg (Real.exp_nonneg _) (pow_nonneg (minus_nonneg hh) n))

variable [Fintype V]
variable (hh : 3 ≤ h) (F : CSPFamily V (Bool × (V → Bool))) (j : V)
variable (B : Fin F.m → Finset V) (b : V → Bool)
variable (ht : F.Typical) (hl : F.law = law V hh)
variable (hm : ∀ i ∈ atVertex F.scope j, Marked h j (F.pred i))
variable (hs : ∀ i ∈ atVertex F.scope j, F.scope i = insert j (B i))
variable (hj : ∀ i ∈ atVertex F.scope j, j ∉ B i)
include ht hl hm hs hj

/-- A pointwise bound that also covers the non-greedy partition event. -/
theorem mask_bound (r x : V → Bool) :
    MeanRule.response F j r x b ≤
      (atVertex F.scope j).card * envelope hh (frozen B (atVertex F.scope j) r).card := by
  cases hr : r j
  · rw [MeanRule.score_eq,Partition.empty _ _ hr]
    simp only [Smooth.score,subtotal,Finset.sum_empty,zero_mul,Avg.constant]
    exact mul_nonneg (Nat.cast_nonneg _) (envelope_nonneg _ _)
  rw [← at_greedy F.scope B j hs hj hr]
  exact response_bound hh F j r x b ht hl (fun i hi =>
    hm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,site _ hi⟩))
    (Nat.cast_le.mpr (active_le F.scope r j))

/-- Average at a marked site under the original random masks. -/
theorem random (hw : ∀ i ∈ atVertex F.scope j, (B i).card = h)
    (hd : ((atVertex F.scope j) : Set (Fin F.m)).PairwiseDisjoint B)
    (hc : 2*((atVertex F.scope j).card:ℝ) = size h * size h) :
    MeanRule.gain F j b ≤ (atVertex F.scope j).card * (2*Real.exp (-size h/1024)) := by
  have he := Avg.mono (uniformCube (V := V)) fun r =>
    Avg.mono (uniformCube (V := V)) (mask_bound hh F j B b ht hl hm hs hj r)
  simp only [Avg.constant,Avg.mul,envelope,Avg.add,mask_moment B _ hw hd] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (discount hh (by linarith [eight hh] : 1 ≤ size h) hc) (Nat.cast_nonneg _))

end Qatlib.Papers.QAOACSP16.MainResults.Holes
