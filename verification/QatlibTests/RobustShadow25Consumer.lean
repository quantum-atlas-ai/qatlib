/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.RobustShadow25.CoverDecoder
public import Qatlib.Papers.RobustShadow25.RemovalAndTrim
import Mathlib.Tactic.NormNum

/-!
# Finite robust shadow consumers

Consume the pairwise Helstrom decoder and the finite event removal bound.
An exact tied record checks how rank trimming differs from strict quantile filtering.
-/

public section

namespace QatlibTests.RobustShadow25Consumer

open Qatlib.Concepts.MixedFidelity.FidelityMetric
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.RobustShadow25.CoverDecoder
open Qatlib.Papers.RobustShadow25.RemovalAndTrim

/-- Simultaneous pairwise acceptance estimates suffice to decode a state from a finite net. -/
theorem use_cover_decoder {D : ℕ} {I : Type} [Fintype I] [Nonempty I]
    (net : I → Operator D) (hnet : ∀ i, IsDensityOperator (net i))
    (ρ : Operator D) (hρ : IsDensityOperator ρ) (estimate : I → I → ℝ)
    (k : I) (ε : ℝ) (hcover : traceDistance ρ (net k) ≤ ε / 5)
    (haccuracy : ∀ i j,
      |accepted (separatingPOVM net hnet i j) ρ hρ - estimate i j| ≤ ε / 5) :
    ∃ l, traceDistance ρ (net l) ≤ ε := by
  obtain ⟨l, _, hl⟩ := exists_cover_decoder net hnet ρ hρ estimate k ε hcover haccuracy
  exact ⟨l, hl⟩

/-- A normalized second central moment gives the finite event removal bound at order two. -/
theorem use_second_moment {X : Type} [Fintype X] [DecidableEq X]
    (p : FinDist X) (score : X → ℝ) (removed : Finset X)
    (hmass : removedMass p removed ≤ 1 / 2) (hmoment : centralMoment p score 2 ≤ 1) :
    |retainedMean p score removed - p.expect score| ≤
      2 * removedMass p removed ^ (1 - (2 : ℝ)⁻¹) :=
  unit_moment_removal p score removed 2 (by norm_num) hmass hmoment

/-- Direct Pauli readout identifies a quarter-distance instance of the printed Bernoulli laws. -/
theorem use_binary_tv :
    FiniteInformationDivergence.tv
      (binaryReadout (3 / 4) (by norm_num) (by norm_num))
      (binaryReadout (1 / 2) (by norm_num) (by norm_num)) = 1 / 4 :=
  matched_readout_counterexample.1

/-- With ten tied scores, rank trimming retains six values while strict filtering retains zero. -/
theorem use_tied_record :
    trimOpenInterval (List.replicate 10 (0 : ℕ)) 0 0 = [] ∧
      (trimRanks (List.replicate 10 (0 : ℕ)) 2).length = 6 := by
  refine ⟨(tied_quantile_counterexample (0 : ℕ) 10 2 (by decide)).1, ?_⟩
  rw [trim_ranks_length, List.length_replicate]

end QatlibTests.RobustShadow25Consumer
