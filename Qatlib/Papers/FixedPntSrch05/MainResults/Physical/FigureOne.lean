/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.SimpleScheme
public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.PhaseBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The simple one-step scheme and the actual π/3 comparison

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
open GeneralAncilla
variable {s L : ℝ}

namespace Bias

open Qatlib.Papers.QuantumSearch05.MainResults
open Qatlib.Foundations.InstrumentCore.Measurement

/-- The actual one-wire membership test produces the polynomial shown as
curve a in Figure 1. -/
theorem curve_a [Fintype I] [DecidableEq I] (M : I → Bool) {U : Matrix I I ℂ}
    (h : U ∈ unitaryGroup I ℂ) (s : I) :
    let ε := mass M false (ApplyGate U (Ket s))
    simpleError M U s 1 = 4*ε^3 - 4*ε^2 + ε := by
  rw [simple_law M h]
  ring

/-- Curve b is obtained from the actual phase-search matrix. -/
theorem curve_b [Fintype I] [DecidableEq I] (M : I → Bool) {U : Matrix I I ℂ}
    (h : U ∈ unitaryGroup I ℂ) (s : I) :
    mass M false (fixedPointStep U (Projector (Phase.marked M)) s *ᵥ Ket s) =
      mass M false (ApplyGate U (Ket s)) ^ 3 := by
  have ha := Phase.same_failure M h s 1
  rw [(figure_two M h s (queries 1)).1] at ha
  exact ha

/-- On the interval from one half to one the one-step error is strictly
increasing as a function of the initial error. -/
theorem increasing :
    StrictMonoOn (fun ε : ℝ => ε*(2*ε-1)^2) (Set.Icc (1/2:ℝ) 1) := by
  intro x hx y _ h
  have hp : 0 ≤ 2*x-1 := by linarith [hx.1]
  have hs := pow_lt_pow_left₀ (show 2*x-1 < 2*y-1 by linarith) hp (by decide : 2 ≠ 0)
  exact (mul_lt_mul_of_pos_left hs (by linarith : 0 < x)).trans_le
    (mul_le_mul_of_nonneg_right h.le (sq_nonneg _))

/-- The balanced coin always places the joint initial failure at or above
the decreasing-error regime described before Figure 2. -/
theorem regime [Fintype I] (M : I → Bool) {ψ : QState I} (h : Normalized ψ) :
    mass (select M) false (joint (coin (1/2)) ψ) ∈ Set.Icc (1/2:ℝ) 1 := by
  rw [initial_reject M h]
  constructor
  · linarith [mass_nonneg M false ψ]
  · rw [missed M h]
    linarith [mass_nonneg M true ψ]

end Bias

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
