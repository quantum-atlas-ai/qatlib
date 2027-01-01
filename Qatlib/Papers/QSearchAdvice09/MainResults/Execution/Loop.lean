/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Bands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact stopping round of geometric quantum search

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

namespace Geometric

namespace Family
variable (b : Ratio)

/-- Access count of the complete test at round j. -/
def price (n j : ℕ) := (rotations (block b n j).card:ℝ)+1

/-- Prefix price through the block containing the unique mark. -/
def latency (x : Fin n) := ∑ i ∈ Finset.range (stage b x+1), price b n i

/-- Algorithm 1, with a finite cap and a default for unreachable
paths. It stops immediately after the first successful verification. -/
def loop (e : Layout n d) (z : Fin d) : ℕ → ℕ → Plan n d
  | 0, _ => answer (e z).1.1
  | l+1, j => if n ≤ offset b j then answer (e z).1.1
    else testBlock e (block b n j) z (loop e z l (j+1))

/-- Every reached suffix of Algorithm 1 returns the required label.
The query expectation is the sum over just the blocks it attempts. -/
theorem remaining (e : Layout n d) (z : Fin d) (x : Fin n) (u v : ℝ)
    (l j : ℕ) (ha : j ≤ stage b x) (hb : stage b x < j+l) :
    play (query e x) (loop b e z l j) z (Ket z) x u v =
      u + v * ∑ i ∈ Ico j (stage b x+1), price b n i := by
  induction l generalizing j with
  | zero => omega
  | succ l ih =>
    have hx := (mem_filter.mp ((belongs b x (stage b x)).mpr rfl)).2.1
    have hj : offset b j < n := (((ordered b).monotone ha).trans hx).trans_lt x.isLt
    rw [loop,ite_eq_right (not_le.mpr hj),block_value]
    by_cases h : stage b x=j
    · subst j
      rw [ite_eq_left ((belongs b x _).mpr rfl),show Ico (stage b x) (stage b x+1) =
        {stage b x} from by ext i; simp only [mem_Ico,mem_singleton];omega,
        sum_singleton,add_comm]
      rfl
    · rw [ite_eq_right (mt (belongs b x j).mp h),ih (j+1) (by omega) (by omega),
        ← sum_Ico_sub_bot _ (by omega : j < stage b x+1)]
      unfold price
      ring

/-- An oracle-independent plan implementing Algorithm 1 on n labels. -/
def plan (e : Layout n d) (z : Fin d) := loop b e z n 0

/-- One procedure works for all marks, including the first and last
labels and the possibly truncated final block. -/
theorem search (e : Layout n d) (z : Fin d) (x : Fin n) (u v : ℝ) :
    play (query e x) (plan b e z) z (Ket z) x u v = u + v * latency b x := by
  rw [plan,remaining b _ _ _ _ _ _ _ (Nat.zero_le _) (by simpa using stage_lt b x),
    ← Finset.range_eq_Ico,latency]

end Family

/-- Prices and execution for the explicit constant in Proposition 2.1. -/
abbrev price := Family.price euler
abbrev latency := Family.latency (n := n) euler
abbrev plan := Family.plan (n := n) (d := d) euler

theorem search (e : Layout n d) (z : Fin d) (x : Fin n) (u v : ℝ) :
    play (query e x) (plan e z) z (Ket z) x u v = u + v * latency x :=
  Family.search euler e z x u v

end Geometric
end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
