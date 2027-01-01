/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Moments
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Solving the shifted equation on the joint moment kernel
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory


/-- The two cross terms involving the input itself cancel
in the derivative of the variation-of-constants solution. -/
theorem cancellation {f u v : Packet}
    (hu : diff u = times (primary d) (primary_smooth d) f)
    (hv : diff v = times (secondary d) (secondary_smooth d) f) :
    diff (times (primary d) (primary_smooth d) v - times (secondary d) (secondary_smooth d) u) =
      times (deriv (primary d)) (primary_smooth d).deriv' v -
      times (deriv (secondary d)) (secondary_smooth d).deriv' u := by
  ext x
  rw [map_sub,sub_eval,times_diff,times_diff,hu,hv,
    times_eval,times_eval,sub_eval,times_eval,times_eval]
  ring

/-- The Wronskian recovers the input after applying the
shifted differential operator. -/
theorem inverse_identity {f u v : Packet}
    (hu : diff u = times (primary d) (primary_smooth d) f)
    (hv : diff v = times (secondary d) (secondary_smooth d) f) :
    shiftedOperator d
      (times (primary d) (primary_smooth d) v - times (secondary d) (secondary_smooth d) u) = f := by
  ext x
  rw [shifted_eval,cancellation hu hv,map_sub,sub_eval,sub_eval,
    times_diff,times_diff,(primary_equation d x).deriv,(secondary_equation d x).deriv,
    hu,hv,times_eval,times_eval,times_eval,times_eval,Complex.ofReal_mul,Complex.ofReal_mul]
  calc
    _ = Complex.ofReal (primary d x * deriv (secondary d) x - secondary d x * deriv (primary d) x)
        * f x := by
      rw [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_mul]
      ring
    _ = _ := by rw [wronskian,Complex.ofReal_one,one_mul]

/-- Vanishing of the two homogeneous moments is sufficient for
a compactly supported smooth solution of the shifted equation.
The statement is algebraic, without passing to a closure. -/
theorem solve {f : Packet} (h₁ : first d f = 0) (h₂ : second d f = 0) :
    ∃ w : Packet, shiftedOperator d w = f := by
  obtain ⟨u,hu⟩ := primitive (times (primary d) (primary_smooth d) f) h₁
  obtain ⟨v,hv⟩ := primitive (times (secondary d) (secondary_smooth d) f) h₂
  exact ⟨_,inverse_identity hu hv⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
