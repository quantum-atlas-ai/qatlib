/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise.Law
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Conditioning a finite record on an observed label
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise

open Qatlib.Foundations.PureStateMath

variable {I J K : Type} {n m a b k g : ℕ} {t : ℝ}

namespace Law

variable [Fintype I] [Fintype J] [DecidableEq J]

/-- The law of a deterministic function of a finite record. -/
def observe (μ : Law I) (f : I → J) : Law J where
  mass j := ∑ i, if f i = j then μ.mass i else 0
  nonneg j := Finset.sum_nonneg fun i _ =>
    ite_nonneg (μ.nonneg i) le_rfl
  normalized := by
    rw [Finset.sum_comm]
    simp [μ.normalized]

theorem observe_mean (μ : Law I) (f : I → J) (g : J → ℝ) :
    (μ.observe f).mean g = μ.mean (fun i => g (f i)) := by
  simp only [mean,observe,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

/-- On a null event choose the original law. The weighted identity
below shows that the choice has no effect, including at time zero. -/
def given (μ : Law I) (f : I → J) (j : J) : Law I :=
  let w := (μ.observe f).mass j
  if hw : w = 0 then μ else {
    mass := fun i => (if f i = j then μ.mass i else 0) / w
    nonneg := fun i => div_nonneg
      (ite_nonneg (μ.nonneg i) le_rfl) ((μ.observe f).nonneg j)
    normalized := by rw [←Finset.sum_div]; exact div_self hw
  }

theorem given_mass (μ : Law I) (f : I → J) (j : J) (i : I) :
    (μ.observe f).mass j * (μ.given f j).mass i = if f i = j then μ.mass i else 0 := by
  let w := (μ.observe f).mass j
  by_cases hw : w = 0
  · rw [show (μ.observe f).mass j = 0 from hw,zero_mul]
    have h : ∀ k ∈ Finset.univ, 0 ≤ (if f k = j then μ.mass k else 0) :=
      fun k _ => ite_nonneg (μ.nonneg k) le_rfl
    exact ((Finset.sum_eq_zero_iff_of_nonneg h).mp hw i (Finset.mem_univ _)).symm
  · simp only [given,show (μ.observe f).mass j ≠ 0 from hw,dite_false]
    exact mul_div_cancel₀ _ hw

theorem total (μ : Law I) (f : I → J) (g : J → I → ℝ) :
    (μ.observe f).mean (fun j => (μ.given f j).mean (g j)) =
      μ.mean (fun i => g (f i) i) := by
  simp only [mean,Finset.mul_sum,←mul_assoc,given_mass]
  rw [Finset.sum_comm]
  simp [ite_mul]

theorem scale (μ : Law I) (a : ℝ) (f : I → ℝ) :
    a * μ.mean f = μ.mean (fun i => a * f i) := by
  rw [mean,mean,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

end Law

end Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise
