/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Evolution.TimeEvolution.TimeOrderedEvolution

@[expose] public section

/-!
# Physical time and interpolation time

In [AharonovEtAl2007Adiabatic], §2.2, the interpolation parameter is
physical time divided by the duration. The time-ordered solution on the
unit interpolation interval therefore has the same final propagator as
the solution on the physical time interval.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- Scaling the time argument of a continuous generator and multiplying
the generator by the same scale leaves the corresponding final propagator
unchanged. -/
theorem ordered_evolution_scale_time {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℂ) (hA : Continuous A) (T : ℝ) :
    orderedEvolution (fun u => T • A (T * u)) 0 1 = orderedEvolution A 0 T := by
  let B := fun u => T • A (T * u)
  let f := orderedEvolution B 0
  let g := fun u => orderedEvolution A 0 (T * u)
  have hB : Continuous B := by dsimp [B]; fun_prop
  have h0 : f 0 = g 0 := by simp [f, g]
  have hg := ordered_matrix_ode_unique B hB f g 0 h0
    (orderedEvolution_hasDerivAt B hB 0) (fun u => by
      have hlinear : HasDerivAt (fun v : ℝ => T * v) T u :=
        hasDerivAt_const_mul T
      have hchain := (orderedEvolution_hasDerivAt A hA 0 (T * u)).scomp u hlinear
      rw [smul_neg, ← Matrix.smul_mul] at hchain
      exact hchain)
  simpa only [f, g, B, mul_one] using congrFun hg 1

/-- For the sign of Schrödinger's equation used in §2.1, the normalized
generator `-i T H(u)` and physical generator `-i H(t/T)` give exactly the
same propagator at their corresponding terminal times. -/
theorem schrodinger_physical_time {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : ℝ → Matrix ι ι ℂ) (hH : Continuous H) (T : ℝ) (hT : T ≠ 0) :
    orderedEvolution (fun u => (-(Complex.I * (T : ℂ))) • H u) 0 1 =
      orderedEvolution (fun t => (-Complex.I) • H (t / T)) 0 T := by
  let A := fun t => (-Complex.I) • H (t / T)
  have hA : Continuous A := by dsimp [A]; fun_prop
  have hs : (fun u => T • A (T * u)) = fun u => (-(Complex.I * (T : ℂ))) • H u := by
    funext u
    ext i j
    simp only [A, mul_div_cancel_left₀ _ hT, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    ring
  simpa only [hs, A] using ordered_evolution_scale_time A hA T

end Qatlib.Papers.AdiabEquiv04.MainResults
