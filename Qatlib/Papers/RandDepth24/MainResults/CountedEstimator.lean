/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RandDepth24.MainResults.OrderSelection
public import Qatlib.Papers.RandDepth24.MainResults.SampledEvolution
public import Qatlib.Papers.RandDepth24.MainResults.ShotBudget

@[expose] public section

/-!
# A sufficient shot count and gate budget for the conditioned design

For the estimation experiment of [RandDepth24], the deterministic
bias and shot error share the tolerance. The shot count is a rounded
real threshold derived from the actual Richardson weights. Each
measurement shot runs one uncontrolled exponential per sampled term.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.CommutLCHS26.MainResults.ChebyshevNodes
open scoped BigOperators

namespace Qatlib.Papers.RandDepth24.MainResults

/-- A sufficient integer number of fresh shots at every node. -/
noncomputable def conditionedShots (m : ℕ) (ε δ : ℝ) : ℕ :=
  ⌈max 1 (8 * (∑ i : Fin m, (weight m i)^2) * Real.log (2 / δ) / ε^2)⌉₊

/-- The conditioned weights have positive squared norm because they
sum to one. -/
theorem conditioned_weight_sq_pos (m : ℕ) (hm : 0 < m) : 0 < ∑ i : Fin m, (weight m i)^2 := by
  have hone : ∑ i : Fin m, weight m i = 1 := by
    simpa using weight_moments m hm 0 hm
  have hn : ∃ i : Fin m, weight m i ≠ 0 := by
    by_contra! h
    simp [h] at hone
  obtain ⟨j, hj⟩ := hn
  exact (sq_pos_of_ne_zero hj).trans_le
    (Finset.single_le_sum (f := fun i : Fin m => (weight m i)^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j))

/-- Rounded allocation meets the explicit statistical work budget. -/
theorem conditioned_shots_spec (m : ℕ) (ε δ : ℝ) (hε : 0 < ε) :
    0 < conditionedShots m ε δ ∧
      8 * (∑ i : Fin m, (weight m i)^2) * Real.log (2 / δ) ≤ conditionedShots m ε δ * ε^2 := by
  unfold conditionedShots
  have hceil := Nat.le_ceil (max 1 (8 * (∑ i : Fin m, (weight m i)^2) * Real.log (2 / δ) / ε^2))
  have h1 := (le_max_left (1 : ℝ) _).trans hceil
  refine ⟨by exact_mod_cast h1, ?_⟩
  apply (div_le_iff₀ (sq_pos_of_pos hε)).mp
  exact (le_max_right (1 : ℝ) _).trans hceil

/-- The conditioned qFLO measurement schedule has failure mass at most
`δ` for normalized bounded measurements, once the deterministic
weighted node expectation uses at most half of the bias tolerance. -/
theorem conditioned_estimator_tail {O : Type*} [Fintype O] [DecidableEq O]
    (m : ℕ) (hm : 0 < m) (nodeLaw : Fin m → FinDist O) (read : O → ℝ)
    (B ε δ target : ℝ) (hB : 0 < B) (hε : 0 < ε) (hδ : 0 < δ)
    (hread : ∀ o, |read o| ≤ B)
    (hbias : |(∑ j, weight m j * (nodeLaw j).expect read) - target| ≤ (ε / 2) * B) :
    eventMass (qfloShotLaw nodeLaw (conditionedShots m ε δ))
      (fun ω => ε * B ≤ |qfloShotEstimator (weight m) (conditionedShots m ε δ) read ω - target|) ≤ δ := by
  obtain ⟨hshots, hbudget⟩ := conditioned_shots_spec m ε δ hε
  exact qflo_shot_plus_bias nodeLaw (weight m) read (conditionedShots m ε δ) hshots B ε δ target
    hB hread hε hδ (conditioned_weight_sq_pos m hm) hbias hbudget

/-- With the actual integer depths and measurement schedule, all shots
together use at most the number of shots times the sum of the depths,
bounded by the per-node maximum below. -/
theorem conditioned_sampled_gate_budget {L D : ℕ} (K : Fin L → Matrix (Fin D) (Fin D) ℂ)
    (scaledTime : ℝ) (scale m : ℕ) (hm : 0 < m) (ε δ : ℝ)
    (history : Fin m → Fin (conditionedShots m ε δ) → List (Fin L))
    (hlen : ∀ i j, (history i j).length = conditionedDepth scale m i) :
    (∑ i, ∑ j, GateCount (sampledWord K scaledTime (conditionedDepth scale m i) (history i j))) ≤
      m * (conditionedShots m ε δ * (scale * (16 * m^2 + 1)^2)) := by
  rw [repeated_node_gate_count K scaledTime (conditionedDepth scale m)
    (fun _ => conditionedShots m ε δ) history hlen]
  calc
    _ ≤ ∑ _i : Fin m, (conditionedShots m ε δ * (scale * (16 * m^2 + 1)^2)) :=
      Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (conditioned_depth_bound scale m hm i))
    _ = _ := by simp

end Qatlib.Papers.RandDepth24.MainResults
