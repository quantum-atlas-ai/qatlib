/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Lean.Elab.Tactic.Omega
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Qatlib.Concepts.Algebraic.Fourier.PeriodSampling.DlogSamplingLaw.DlogTwoDimSamplingLawStat
public import Qatlib.Concepts.Algebraic.Fourier.PeriodSampling.DlogGoodProb.DlogOriginalContracts
public import Qatlib.Concepts.Algebraic.Fourier.PeriodSampling.DlogSamplingLaw.DlogFourierLaw

@[expose] public section

/-!
# Corrected two-dimensional sampling law

Proves `dlogTwoDimSamplingLaw`, including normalization and the correctly scaled fiber
probability formula. It also refutes the legacy formula, identifying the missing reciprocal
Fourier-modulus factor in the discrete-logarithm sampling analysis associated with [Shor1997].

## Main statements

* `dlogTwoDimSamplingLaw`: Establishes the corrected sampling law.
* `dlogTwoDimSamplingLaw_false`: Refutes the legacy sampling-law contract.

## References

* [Shor, 1997][Shor1997]
-/

set_option backward.isDefEq.respectTransparency false

open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.PeriodSampling.DlogGoodProb

open Qatlib.Foundations.PureStateMath

namespace Qatlib.Concepts.PeriodSampling.DlogSamplingLaw
open Qatlib
open scoped Classical BigOperators
set_option autoImplicit false

/-- The legacy two-dimensional sampling-law contract is false. -/
theorem dlogTwoDimSamplingLaw_false : ¬ DlogTwoDimSamplingLawLegacy := by
  intro h
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have ho : orderOf (2 : ZMod 3) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  have hh := (h 3 4 (2 : ZMod 3) (1 : ZMod 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ho 0 (by simp)).2.2 (0 : Fin 4) (0 : Fin 4) 0 (by norm_num)
  unfold BornProb dlogTwoDimState at hh
  rw [show (3 : ℕ)-1 = 2 by decide] at hh
  simp only [Fin.sum_univ_two] at hh
  have hn : (2 : ZMod 3) ≠ 1 := by decide
  norm_num [offGridPhase, hn] at hh

/-- Establishes normalization and the full and single-fiber Born-probability formulas, including
the reciprocal Fourier-modulus factor, for the discrete-logarithm construction associated
with [Shor1997]. -/
theorem dlogTwoDimSamplingLaw : DlogTwoDimSamplingLaw := by
  intro p q _ g x _hprime hp _hx0 hpq ho r hx
  refine ⟨dlog_state_normalized p q g x (by omega) hpq, ?_, ?_⟩
  · intro c d y
    rfl
  · intro c d k _hk
    rw [BornProb, dlog_single_fiber_amplitude p q g x (by omega) hpq ho r k hx c d]

end Qatlib.Concepts.PeriodSampling.DlogSamplingLaw
