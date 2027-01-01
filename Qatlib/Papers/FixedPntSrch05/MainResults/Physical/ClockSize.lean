/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.ClockMatch
public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.DoubleQuery
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exactly six levels for direct cyclic phase kickback

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}
open Qatlib.Papers.QuantumSearch05.MainResults
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
variable [Fintype I] [DecidableEq I] {U P : Matrix I I ℂ} {ψ : QState I}

namespace Phase

/-- The desired phase has exact order six. -/
theorem primitive : IsPrimitiveRoot piThird 6 := by
  rw [Recovery.phase_exp]
  have he : (((Real.pi/3:ℝ):ℂ)*Complex.I) = 2 * Real.pi * Complex.I / ((6:ℕ):ℂ) := by
    push_cast
    ring
  rw [he]
  exact Complex.isPrimitiveRoot_exp 6 (by decide)

open scoped Fin.NatCast in
/-- For direct kickback from one cyclic decrement, the dimension has to be
divisible by six. This statement concerns only that implementation. -/
theorem cyclic [NeZero n] {v : Fin n → ℂ} (hx : ∃ x, v x ≠ 0)
    (h : ∀ x, v (x-1) = piThird * v x) : 6 ∣ n := by
  obtain ⟨x,hx⟩ := hx
  have he : ∀ k : ℕ, v (x - (k:Fin n)) = piThird^k * v x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,← sub_sub,h,ih,pow_succ']
      ring
  have hn := he n
  rw [Fin.natCast_self,sub_zero] at hn
  exact primitive.dvd_of_pow_eq_one n (mul_right_cancel₀ hx (hn.symm.trans (one_mul _).symm))

/-- The actual normalized clock of the π/3 algorithm attains the bound. -/
theorem attained :
    (∑ x, ‖Recovery.clock x‖ ^ 2) = 1 ∧
    (∀ x, Recovery.clock (x-1) = piThird * Recovery.clock x) ∧
    ∀ (n : ℕ) [NeZero n] (v : Fin n → ℂ), (∃ x, v x ≠ 0) →
      (∀ x, v (x-1) = piThird * v x) → 6 ≤ n :=
  ⟨Recovery.clock_unit,Recovery.clock_back,fun n _ _ h₁ h₂ =>
    Nat.le_of_dvd (NeZero.pos n) (cyclic h₁ h₂)⟩

/-- Replacing the modular oracle by a bit flip and then uncomputing changes
the query cost but preserves every data amplitude. -/
theorem alternative (M : I → Bool) (U : Matrix I I ℂ) (s : I) (n : ℕ) :
    let w := (fixedPointTargetWord s n).flatMap expand
    Fintype.card Bool = 2 ∧ preparedDataQueries w = 2*queries n ∧
      evaluatePrepared (testGate M) (LiftGate U) w *ᵥ blank (Ket s) =
        blank (iterate U (Projector (marked M)) s n *ᵥ Ket s) := by
  refine ⟨Fintype.card_bool,?_,?_⟩
  · rw [(expanded_counts _).1,(fixed_point_target_word_counts s n).1]
  · rw [execute,fixed_point_target_word_evaluate]

end Phase

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
