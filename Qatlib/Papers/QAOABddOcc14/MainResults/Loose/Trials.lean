/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Loose.Limit
public import Qatlib.Papers.QAOABddOcc14.MainResults.GridBound.Success
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Two trials can fail even at a good angle in the printed interval
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Loose

open Physical GridBound

open Qatlib.Papers.QAOAOrig14.MainResults
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Filter

/-- Ceilings do not resolve the obstruction. Rounding up 2 ln 2 gives two. -/
theorem trials : shots two.numEquations = 2 := by
  rw [size,shots,Nat.ceil_eq_iff (by decide)]
  norm_num
  have h₁ := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹) (by norm_num)
  rw [Real.log_inv] at h₁
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  constructor <;> linarith

/-- For this instance exactly the four optimal assignments reach (45). -/
theorem bad_set {D : ℕ} (hd : 0 < D) (hx : 10^9 ≤ Real.log D) :
    Finset.univ.filter (fun x => (clauses two).cost x < target D two.numEquations) = bad := by
  have hl : 1 ≤ Real.log D := by linarith only [hx]
  have hs : 1 ≤ Real.sqrt D := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ D from hd))
  have huge : 2 ≤ 101 * Real.sqrt D * Real.log D := by
    nlinarith only [one_le_mul_of_one_le_of_one_le hs hl]
  have h₁ : 1 < target D two.numEquations := by
    rw [size,target_eq,gain]
    push_cast
    have hp : 0 < 101 * Real.sqrt D * Real.log D := by linarith only [huge]
    linarith only [div_pos (by norm_num : (0:ℝ) < 2) hp]
  have h₂ : target D two.numEquations ≤ 2 := by
    rw [size,target_eq,gain]
    push_cast
    linarith only [(div_le_one (by linarith only [huge])).mpr huge]
  apply Finset.ext
  intro x
  simp only [bad,Finset.mem_filter,Finset.mem_univ,true_and,cost]
  constructor
  · intro hx
    have hc : two.satisfiedCount x < 2 := by exact_mod_cast hx.trans_le h₂
    omega
  · intro hc
    exact lt_of_le_of_lt (by exact_mod_cast hc) h₁

/-- Probability that the two-shot physical record reaches the target in at least one entry. -/
def hit (D : ℕ) (γ : ℝ) : ℝ :=
  (Sampling.law (clauses two) (p := 1) (fun _ => Real.pi/4) (fun _ => γ)).probEvent
    (fun ω : Fin (shots two.numEquations) → Basis 4 =>
      ∃ i, target D two.numEquations ≤ (clauses two).cost (ω i))

/-- The miss event is exactly two independent draws from the bad set. -/
theorem complement {D : ℕ} (hd : 0 < D) (hx : 10^9 ≤ Real.log D) (γ : ℝ) :
    hit D γ + miss γ ^ 2 = 1 := by
  have h := Sampling.records_partition (clauses two) (p := 1) (fun _ => Real.pi/4)
    (fun _ => γ) (target D two.numEquations) 2
  rw [FiniteLikelihood.all_samples_mass _ 2
    (fun x => (clauses two).cost x < target D two.numEquations),bad_set hd hx] at h
  unfold hit miss
  rw [trials]
  simp only [Sampling.law,weight] at h ⊢
  exact h

end Qatlib.Papers.QAOABddOcc14.MainResults.Loose
