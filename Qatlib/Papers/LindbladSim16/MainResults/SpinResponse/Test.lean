/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SpinResponse.Block
public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Separation
public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Local

@[expose] public section

/-!
# Testing a projected amplitude by the full diamond metric
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SpinResponse

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler

variable {D m : ℕ} {S : Spec D m} {X Y P : Operator D} {a b r : ℝ}

open Qatlib.Concepts.SchattenDiamond.DiamondNorm

/-- Uniform closeness in diamond norm bounds the real part of
every amplitude obtained by left projection of one coherence. -/
theorem test {F G : Module.End ℂ (Operator D)} {z w : ℂ} {ε : ℝ}
    (hx : 0 < X.traceNorm) (hp : ‖P‖ ≤ 1) (hf : P*F X = z • X)
    (hg : P*G X = w • X) (he : 0 ≤ ε)
    (h : finiteDiamondNorm (F-G) ≤ ENNReal.ofReal ε) :
    |z.re-w.re| ≤ ε := by
  have hu := Reset.test he h X
  have hv : (P*((F-G) X)).traceNorm ≤ ε*X.traceNorm :=
    (Matrix.traceNorm_mul_le_opNorm_traceNorm _ _).trans
      ((mul_le_of_le_one_left (Matrix.traceNorm_nonneg _) hp).trans hu)
  rw [LinearMap.sub_apply,Matrix.mul_sub,hf,hg,←sub_smul,Matrix.traceNorm_smul] at hv
  exact (Complex.abs_re_le_norm (z-w)).trans (le_of_mul_le_mul_right hv hx)

variable {W : Type} [Fintype W]

open Qatlib.Papers.LindbladSim16.MainResults.GateBound

/-- Projection onto the original data basis vector of the probe. -/
def pick (x : Finset W) : Operator (dim W) := Matrix.single (basis W x) (basis W x) 1

theorem pick_bound (x : Finset W) : ‖pick x‖ ≤ 1 := local_unit _ _

theorem pick_self (x : Finset W) : pick x * probe x = probe x := by
  simp [pick,probe]

theorem pick_other {x y : Finset W} (h : x ≠ y) : pick x * probe y = 0 := by
  simp [pick,probe,h]

end Qatlib.Papers.LindbladSim16.MainResults.SpinResponse
