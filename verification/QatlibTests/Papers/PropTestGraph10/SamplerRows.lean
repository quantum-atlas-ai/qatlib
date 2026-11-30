/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.PropTestGraph10.MainResults.Model.Distribution
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section


/-! # Full original sampler claims with impossible admitted sample spaces

These are countermodels to the old domains, not to the fixed paper's
valid sampling parameters. Actual PMlSample fields force impossibility;
the original probability and failure expressions are then evaluated.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
namespace QatlibTests.Papers.PropTestGraph10.SamplerRows
open Qatlib.Papers.PropTestGraph10.MainResults.Model

/-- Positive requested sample size with zero ambient vertices has no actual sampler execution. -/
theorem emptyAmbient (N l c : ℕ) (hN : 0 < N) (E : BoundedDegreeGraph N c → Prop) :
    pmProb (N := N) (c := c) 0 l E=0 := by
  unfold pmProb
  have hz : (∑ S : PMlSample N 0 l c, if E S.toGraph then S.weight else 0)=0 :=
    Finset.sum_eq_zero fun S _ => Fin.elim0 (S.order ⟨0,hN⟩)
  rw [hz]
  simp

/-- Positive ambient size with zero blocks has no actual sampler execution and full failure mass. -/
theorem zeroBlocks (N M c : ℕ) (hM : 0 < M) : pmFailureMass N M 0 c=1 := by
  unfold pmFailureMass pmWeightSum
  have hz : (∑ S : PMlSample N M 0 c, S.weight)=0 :=
    Finset.sum_eq_zero fun S _ => Fin.elim0 (S.blockOf ⟨0,hM⟩)
  rw [hz, sub_zero]

/-- The full old Lemma14 target permits l0 and is contradicted by actual failure mass one at N1/M2. -/
theorem source14False : ¬(∀ (cc : ℝ), 0 ≤ cc → cc < 3/8 →
    ∃ K : ℝ, 0 < K ∧ ∀ N M l : ℕ, 1 ≤ N →
      (1 : ℝ)+1/(N : ℝ)^cc ≤ (M : ℝ)/(N : ℝ) →
      (l : ℝ) ≤ (N : ℝ)^(1/4 : ℝ) →
      pmFailureMass N M l 3 ≤ Real.exp (-(K*(N : ℝ)^(0.75-2*cc : ℝ)))) := by
  intro h
  obtain ⟨K,hK,hrest⟩ := h 0 (by norm_num) (by norm_num)
  have hb := hrest 1 2 0 (by norm_num) (by norm_num) (by norm_num)
  rw [zeroBlocks 1 2 3 (by decide)] at hb
  have he : Real.exp (-K) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hK)
  have hh : 1 ≤ Real.exp (-K) := by simpa using hb
  exact (not_le_of_gt he) hh

/-- The full old Lemma16 target permits M0 for all positive N, where the actual conditional probability is zero. -/
theorem source16False : ¬(∀ (a : ℝ) (c : ℕ), 0 < a → 5 ≤ c → 2 < a*(c : ℝ) →
    ∃ α : ℝ, 0 < α ∧ ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → ∀ M : ℕ,
        (M : ℝ) ≤ (1+1/(N : ℝ)^a)*(N : ℝ) →
        1-η ≤ pmProb (N := N) (c := c) M 1 (IsExpander (N := N) (d := c) α)) := by
  intro h
  obtain ⟨α,_hα,hrest⟩ := h 1 5 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨N₀,hN₀⟩ := hrest (1/2) (by norm_num)
  let N := max N₀ 1
  have hn : 0 < N := Nat.zero_lt_one.trans_le (le_max_right N₀ 1)
  have hm : (0 : ℝ) ≤ (1+1/(N : ℝ)^(1 : ℝ))*(N : ℝ) := by positivity
  have hb := hN₀ N (le_max_left N₀ 1) 0 (by simpa only [Nat.cast_zero] using hm)
  rw [emptyAmbient N 1 5 hn] at hb
  norm_num at hb

end QatlibTests.Papers.PropTestGraph10.SamplerRows
