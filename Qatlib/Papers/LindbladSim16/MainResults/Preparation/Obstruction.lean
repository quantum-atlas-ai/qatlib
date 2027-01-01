/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Preparation.Parameters
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The logarithmic loading estimate on page 19 fails for general data

A fixed lossless representation requires enough local gates to write a
large table of positive weights. Failure is witnessed by a retained
one-jump probability. This concerns the stipulated preparation method
independently of whether the Lindblad channel admits other circuits.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Preparation

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {n m g : ℕ} {W : Type} [Fintype W]

open Qatlib.Papers.LindbladSim16.MainResults.GateBound
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults.Circuit

open Qatlib.Papers.LindbladSim16.MainResults.Truncation

variable {r h : ℕ}

open Filter

/-- The proposed cost (log r + log(mq))h at q = 1. -/
def estimate (n : ℕ) :=
  (Real.log (stages n) + Real.log (width n)) * records n

theorem estimate_bound (hn : 8 ≤ n) : estimate n ≤ 792*(n:ℝ)^2 := by
  have hm : (records n:ℝ) ≤ 198*n := by exact_mod_cast record_bound hn
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hu : Real.log (stages n) + Real.log (width n) ≤ 4*n := by
    rw [stages,width,←pow_succ]
    push_cast
    rw [Real.log_pow,Real.log_pow]
    push_cast
    have hl : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    linarith only [hn',hl,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n)]
  exact (mul_le_mul hu hm (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)

/-- The code resolution dominates any fixed multiple of the requested
1/r precision. -/
theorem error_ratio (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, B*tolerance n ≤ accuracy n := by
  filter_upwards [polynomial (128*B) 0] with n hn
  rw [pow_zero,mul_one] at hn
  rw [tolerance,accuracy,stages,mul_comm 2 n,pow_mul]
  push_cast
  field_simp
  linarith only [hn]

/-- No uniform estimate of the proposed size can reproduce all of the
specified event probabilities to O(1/r), even with a different offline
program for each table and unlimited clean auxiliary workspace. -/
theorem encoding_false {C : ℝ} (hc : 0 ≤ C) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (W : Type) [Fintype W] [DecidableEq W],
      Fintype.card W ≤ 2^n →
      ∀ e : Encoding n (stages n) (records n) W, ∃ f : Table n,
        (data f).scale = 1 ∧
        ∀ (A : Type) [Fintype A] [DecidableEq A] (g : ℕ) (u : Program W A g),
          (g:ℝ) ≤ C*estimate n →
          ∃ s, B*tolerance n <
            |observe (records_pos n) e s ((realize u).map (probe ∅)) -
              expected f s (stages n)| := by
  filter_upwards [Selector.asymptotic (show 0 ≤ 792*C by positivity) 2,
    eventually_ge_atTop 8,error_ratio B] with n hg hn he
  intro W _ _ hw e
  obtain ⟨f,hf,h⟩ := hard_event (records_pos n) e (stages_pos n) hw hg
  refine ⟨f,hf,?_⟩
  intro A _ _ g u hu
  have hk : (g:ℝ) ≤ 792*C*(n:ℝ)^2 := by
    linarith only [hu,mul_le_mul_of_nonneg_left (estimate_bound hn) hc]
  obtain ⟨s,hs⟩ := h A g u (Nat.le_floor hk)
  exact ⟨s,he.trans_lt hs⟩

/-- A nonvacuous compressed layout with an explicit quadratic wire
budget. Even the pure retained component cannot be loaded in trace
norm with the asserted number of local gates. -/
theorem retained_false {C : ℝ} (hc : 0 ≤ C) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      Nonempty (Encoding n (stages n) (records n) (Fin (register n))) ∧
      register n ≤ 1782*n^2 ∧
      ∀ e : Encoding n (stages n) (records n) (Fin (register n)), ∃ f : Table n,
        ∀ (A : Type) [Fintype A] [DecidableEq A] (g : ℕ)
          (u : Program (Fin (register n)) A g), (g:ℝ) ≤ C*estimate n →
          B*tolerance n < ((realize u).map (probe ∅) - retainedState e f).traceNorm := by
  filter_upwards [encoding_false hc B,polynomial 1782 2,eventually_ge_atTop 8] with n he hp hn
  have hw : Fintype.card (Fin (register n)) ≤ 2^n := by
    rw [Fintype.card_fin]
    exact (register_bound hn).trans (by exact_mod_cast hp.le)
  refine ⟨fits n,register_bound hn,?_⟩
  intro e
  obtain ⟨f,_,hf⟩ := he _ hw e
  refine ⟨f,?_⟩
  intro A _ _ g u hu
  obtain ⟨s,hs⟩ := hf A g u hu
  rw [←observe_preserves (records_pos n) e s (retained_preserves e f)] at hs
  exact hs.trans_le (observe_error _ _ _ _ _)

end Qatlib.Papers.LindbladSim16.MainResults.Preparation
