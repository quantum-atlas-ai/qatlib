/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Greedy.Cotangent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The scalar update agrees with the probability of the executed schedule
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Greedy

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Finset
open scoped Matrix
open Complex (I exp)
open Momentum

variable {n k j : ℕ}



/-- Number the active modes in any order. Equation (3.12) is invariant
under this numbering. -/
theorem scalar (n t : ℕ) [NeZero n] (e : Fin n ≃ ↥(modes n (t+1))) :
    prob n (t+1) = greedyProbStep n (prob n t) (fun i => correction n t (e i).val) := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hsum :
      (∑ i : Fin n, sqrt (prob n t + correction n t (e i).val ^ 2)) =
      sqrt n * total n (t+1) := by
    rw [← active_sum n (t+1), ← sum_coe_sort (s := modes n (t+1)), mul_sum]
    apply Fintype.sum_equiv e
    intro i
    exact corrected t (e i).val (e i).property
  rw [greedyProbStep, hsum, probability, mul_pow, mul_pow, Real.sq_sqrt hn.le]
  field_simp

theorem scalar_exists (n t : ℕ) [NeZero n] :
    ∃ e : Fin n ≃ ↥(modes n (t+1)),
      prob n (t+1) = greedyProbStep n (prob n t) (fun i => correction n t (e i).val) := by
  let e : Fin n ≃ ↥(modes n (t+1)) := Fintype.equivOfCardEq (by simp [count])
  exact ⟨e, scalar n t e⟩

end Qatlib.Papers.OrderedInsert99.MainResults.Greedy
