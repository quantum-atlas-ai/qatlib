/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.Concentration.ProbabilityInterfaces

@[expose] public section

/-!
# Sampling error of the measured Richardson estimator

Theorem 1 of [RandDepth24] estimates each qDRIFT node independently.
The centered error of the combined estimator depends on the squared
Richardson weight norm. The dependence is kept explicit, including
the factor needed to turn a deviation threshold into a shot budget.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
open scoped BigOperators

namespace Qatlib.Papers.RandDepth24.MainResults

variable {O : Type*} [Fintype O] [DecidableEq O] {m : ℕ}

/-- Each node is measured on fresh, independent qDRIFT histories. -/
def qfloShotLaw (node : Fin m → FinDist O) (shots : ℕ) : FinDist (Fin m × Fin shots → O) :=
  independent fun i : Fin m × Fin shots => node i.1

/-- The weighted sum of the empirical means at the Richardson nodes. -/
noncomputable def qfloShotEstimator (a : Fin m → ℝ) (shots : ℕ) (read : O → ℝ)
    (ω : Fin m × Fin shots → O) : ℝ :=
  weightedSum (fun i : Fin m × Fin shots => a i.1 / shots) (fun _ => read) ω

/-- Averaging independent shots leaves the exact Richardson-weighted
sum of the node expectations. -/
theorem qflo_shot_expectation (node : Fin m → FinDist O) (a : Fin m → ℝ)
    (shots : ℕ) (hshots : 0 < shots) (read : O → ℝ) :
    (qfloShotLaw node shots).expect (qfloShotEstimator a shots read) =
      ∑ j, a j * (node j).expect read := by
  change (independent fun i : Fin m × Fin shots => node i.1).expect
    (weightedSum (fun i => a i.1 / shots) (fun _ => read)) = _
  rw [ProbabilityInterfaces.independent_weighted_expectation, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [show (shots : ℝ) ≠ 0 by exact_mod_cast hshots.ne']

private theorem qflo_shot_denom (a : Fin m → ℝ) (shots : ℕ) (hshots : 0 < shots) (B : ℝ) :
    (∑ i : Fin m × Fin shots, (a i.1 / (shots : ℝ))^2 * (B - (-B))^2) =
      4 * B^2 * (∑ j, (a j)^2) / shots := by
  rw [Fintype.sum_prod_type, Finset.mul_sum _ _ _, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [show (shots : ℝ) ≠ 0 by exact_mod_cast hshots.ne']
  ring

/-- With bounded readouts, the failure probability is at most
`2 exp(-2 u² / (4 B² ∑ᵢ aᵢ² / shots))`. -/
theorem qflo_shot_tail (node : Fin m → FinDist O) (a : Fin m → ℝ) (read : O → ℝ)
    (shots : ℕ) (hshots : 0 < shots) (B u : ℝ) (hB : 0 < B)
    (hread : ∀ o, |read o| ≤ B) (hu : 0 < u) (ha : 0 < ∑ j, (a j)^2) :
    eventMass (qfloShotLaw node shots)
      (fun ω => u ≤ |qfloShotEstimator a shots read ω - ∑ j, a j * (node j).expect read|) ≤
      2 * Real.exp (-2 * u^2 / (4 * B^2 * (∑ j, (a j)^2) / shots)) := by
  have hb : 0 < (shots : ℝ) := by exact_mod_cast hshots
  have hD : 0 < 4 * B^2 * (∑ j, (a j)^2) / shots := by positivity
  have h := independent_weighted_hoeffding (fun i : Fin m × Fin shots => node i.1)
    (fun i => a i.1 / shots) (fun _ => read) (fun _ => -B) (fun _ => B) u
    (fun _ => by linarith)
    (fun _ o => abs_le.mp (hread o)) hu
    (by rwa [qflo_shot_denom _ _ hshots])
  rw [qflo_shot_denom _ _ hshots] at h
  rw [← qflo_shot_expectation node a shots hshots read]
  exact h

/-- The same weighted estimator succeeds at relative shot tolerance
`ε B` except with mass `δ` once the stated sufficient shot inequality
holds. The signed weights enter through their squared Euclidean norm. -/
theorem qflo_shot_budget (node : Fin m → FinDist O) (a : Fin m → ℝ) (read : O → ℝ)
    (shots : ℕ) (hshots : 0 < shots) (B ε δ : ℝ) (hB : 0 < B)
    (hread : ∀ o, |read o| ≤ B) (hε : 0 < ε) (hδ : 0 < δ) (ha : 0 < ∑ j, (a j)^2)
    (hbudget : 2 * (∑ j, (a j)^2) * Real.log (2 / δ) ≤ shots * ε^2) :
    eventMass (qfloShotLaw node shots)
      (fun ω => ε * B ≤ |qfloShotEstimator a shots read ω - ∑ j, a j * (node j).expect read|) ≤ δ := by
  refine (qflo_shot_tail node a read shots hshots B (ε * B) hB hread (mul_pos hε hB) ha).trans ?_
  have hS : 0 < 2 * ∑ j, (a j)^2 := by positivity
  have hb : (shots : ℝ) ≠ 0 := by exact_mod_cast hshots.ne'
  have hEq : -2 * (ε * B)^2 / (4 * B^2 * (∑ j, (a j)^2) / shots) =
      -((shots : ℝ) * ε^2 / (2 * ∑ j, (a j)^2)) := by
    field_simp [hB.ne', ha.ne', hb]
    ring
  rw [hEq]
  have hh : Real.log (2 / δ) ≤ (shots : ℝ) * ε^2 / (2 * ∑ j, (a j)^2) :=
    (le_div_iff₀ hS).mpr (by simpa only [mul_comm (Real.log (2 / δ))] using hbudget)
  calc
    _ ≤ 2 * Real.exp (-Real.log (2 / δ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hh)) (by norm_num)
    _ = δ := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      field_simp

/-- Split the requested precision as in Equation (104) of [RandDepth24].
The deterministic extrapolation bias uses half of the tolerance; the
independent physical measurements use the other half. -/
theorem qflo_shot_plus_bias (node : Fin m → FinDist O) (a : Fin m → ℝ) (read : O → ℝ)
    (shots : ℕ) (hshots : 0 < shots) (B ε δ target : ℝ) (hB : 0 < B)
    (hread : ∀ o, |read o| ≤ B) (hε : 0 < ε) (hδ : 0 < δ) (ha : 0 < ∑ j, (a j)^2)
    (hbias : |(∑ j, a j * (node j).expect read) - target| ≤ (ε / 2) * B)
    (hbudget : 8 * (∑ j, (a j)^2) * Real.log (2 / δ) ≤ shots * ε^2) :
    eventMass (qfloShotLaw node shots)
      (fun ω => ε * B ≤ |qfloShotEstimator a shots read ω - target|) ≤ δ := by
  refine le_trans ?_ (qflo_shot_budget node a read shots hshots B (ε / 2) δ hB
    hread (by positivity) hδ ha (by nlinarith only [hbudget]))
  apply eventMass_mono
  intro ω hω
  have htriangle := abs_sub_le (qfloShotEstimator a shots read ω)
    (∑ j, a j * (node j).expect read) target
  linarith only [htriangle, hω, hbias]

end Qatlib.Papers.RandDepth24.MainResults
