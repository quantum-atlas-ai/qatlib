/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.GroundTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Differentiation of the physical vectors along the ground path

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
This is an independent analysis of the varying-rate proposal in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Sweep

open Finset Filter Resolvent
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n] {y : ℝ}

open Matrix

/-- Fourier synthesis commutes with differentiation of the real profile. -/
theorem synthesis_deriv (w : V n d) {f : V n d → ℝ → ℝ} {g : V n d → ℝ}
    (h : ∀ m, HasDerivAt (f m) (g m) y) :
    HasDerivAt (fun t => synthesis w (fun m => f m t)) (synthesis w g) y := by
  apply hasDerivAt_pi.mpr
  intro i
  simp only [synthesis,mulVec,dotProduct]
  exact HasDerivAt.fun_sum fun m _ =>
    ((h m).ofReal_comp.mul_const (conj (wave m w))).const_mul (modes n d i m)

/-- Physical derivative of the normalized instantaneous ground vector. -/
theorem ground_deriv (w : V n d) (y : ℝ) :
    HasDerivAt (ground w) (groundSlope w y) y :=
  synthesis_deriv w (fun m => profile_deriv m y)

/-- Physical derivative of the first adiabatic correction. -/
theorem correction_deriv (w : V n d) (y : ℝ) :
    HasDerivAt (correction w) (correctionSlope w y) y :=
  synthesis_deriv w (fun m => transport_deriv m y)

/-- The ground profile is a continuous curve on the full vertex Hilbert space. -/
theorem ground_continuous (w : V n d) : Continuous (ground w) :=
  continuous_iff_continuousAt.mpr fun y => (ground_deriv w y).continuousAt

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
