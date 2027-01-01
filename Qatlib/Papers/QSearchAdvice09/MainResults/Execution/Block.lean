/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Seed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An executed exact test for one or zero marks per block

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Matrix Finset
open Qatlib
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.Execution.CircuitCompile
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.LchsSimulation.StaticLchs

namespace Strategy
open Progress
variable {n d : ℕ}
variable (e : Layout n d)

/-- Use the same unitary and the same paid verification on every
oracle instance, including those with no mark in this block. -/
def testBlock (S : Finset (Fin n)) (z : Fin d) (P : Plan n d) :=
  amplify e (loader e S z).choose (loader e S z).choose_spec.1 z (rotations S.card) P

/-- The amplified success probability is exactly the membership
indicator of this block. -/
theorem block_chance (S : Finset (Fin n)) (z : Fin d) (x : Fin n) :
    chance e (loader e S z).choose z (rotations S.card) x = if x ∈ S then 1 else 0 := by
  rw [chance,(loader e S z).choose_spec.2,MeasureProb,sum_singleton,BornProb,seed_slot]
  by_cases hx : x ∈ S
  · rw [ite_eq_left hx,ite_eq_left hx,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact exact_angle S.card
  simp [hx,amplSuccessProb]

/-- An empty answer in the current block incurs the same test cost
as a hit, then resumes from the reset register. -/
theorem block_value (S : Finset (Fin n)) (z : Fin d) (P : Plan n d)
    (x : Fin n) (u v : ℝ) :
    play (query e x) (testBlock e S z P) z (Ket z) x u v =
      v * ((rotations S.card:ℝ)+1) +
        if x ∈ S then u else play (query e x) P z (Ket z) x u v := by
  rw [testBlock,amplify_rule]
  by_cases hx : x ∈ S <;> simp [block_chance,hx]

/-- The always-valid exact search of the full register will also be
useful as an independent upper bound for the set of admissible costs. -/
theorem entire (z : Fin d) (P : Plan n d) (x : Fin n) (u v : ℝ) :
    play (query e x) (testBlock e univ z P) z (Ket z) x u v =
      u + v*((rotations n:ℝ)+1) := by
  rw [block_value,ite_eq_left (mem_univ _),card_univ,Fintype.card_fin,add_comm]

end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
