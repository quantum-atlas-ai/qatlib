/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The actual word costs with and without the extra test
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open Qatlib.Foundations.QueryWordCore.Circuit
open BHMTTh17 AmplitudeReadoutRefined

variable {N M k : ℕ}


variable {ε : ℝ}

theorem unguarded_cost (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1)
    (d : (m : ℕ) → Fin m → ℤ) :
    meanQueries hN S (basic N e u d false) = Basic.originalCost hN S ε := by
  rw [basic,meanQueries,loop_average,Basic.originalCost]
  congr 1
  funext ω
  rw [basic_end_eval]
  have hm := measured hN S d _ (Basic.final_valid e u ω)
  unfold meanQueries at hm
  simp only [hm,continueRate,Bool.false_eq_true,ite_false,Nat.cast_zero,mul_zero,
    zero_add,one_mul,basicApproxCountTotalCost,Nat.cast_add,spent]

theorem guarded_cost (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1)
    (d : (m : ℕ) → Fin m → ℤ) :
    meanQueries hN S (basic N e u d true) = Basic.checkedCost hN S ε := by
  rw [basic,meanQueries,loop_average,Basic.checkedCost]
  congr 1
  funext ω
  rw [basic_end_eval]
  have hm := measured hN S d _ (Basic.final_valid e u ω)
  unfold meanQueries at hm
  simp only [hm,continueRate,ite_true,mul_zero,zero_add,one_mul,Basic.charge,add_assoc]

theorem guarded_order (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1)
    (d : (m : ℕ) → Fin m → ℤ) :
    4 * Basic.size N S.card ε ≤ meanQueries hN S (basic N e u d true) ∧
    meanQueries hN S (basic N e u d true) ≤ 4000 * Basic.size N S.card ε := by
  rw [guarded_cost]
  exact Basic.uniform_cost hN S e u

/-- The obstruction is already present in the executed Boolean evaluations
of the original algorithm, at arbitrarily large input sizes. -/
theorem no_uniform (C : ℝ) (L : ℕ) :
    ∃ (N : ℕ) (hN : 0 < N) (e : 0 < 1/(N:ℝ)) (u : 1/(N:ℝ) ≤ 1), L ≤ N ∧
      ∀ d, C * sqrt N < meanQueries hN ∅ (basic N e u d false) := by
  obtain ⟨N,hN,hL,e,u,h⟩ := Basic.no_uniform_empty C L
  exact ⟨N,hN,e,u,hL,fun d => by rw [unguarded_cost]; exact h⟩

end Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive
