/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.ResetState
public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.TaylorControl
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A lower bound for the actual vector error in Equation (118)

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.LindbladSim16.MainResults.Reset
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Concepts.ReferenceError.RefTraceError
variable {δ : ℝ}
open Qatlib.Foundations.PureStateMath.BornBridge

namespace ResetExample

/-- The remainder after the identity and linear terms of the exact time evolution. -/
def remainder (t : ℝ) (x : QState (Fin 2)) :=
  let A := exponent off t
  toEuclidean_fromVec ((NormedSpace.exp A - (1 + A)) *ᵥ (seed *ᵥ x))

/-- Euclidean norm of the second term, with its exact time coefficient. -/
theorem leading (t : ℝ) (x : QState (Fin 2)) :
    let A := exponent off t
    ‖toEuclidean_fromVec (((1/2 : ℂ) • A^2) *ᵥ (seed *ᵥ x))‖ =
      (t^2/2) * ‖toEuclidean_fromVec (off^2 *ᵥ (seed *ᵥ x))‖ := by
  dsimp only [exponent]
  rw [smul_pow,smul_smul,Matrix.smul_mulVec]
  change ‖((1/2:ℂ) * (-(Complex.I * (t:ℂ)))^2) •
    toEuclidean_fromVec (off^2 *ᵥ (seed *ᵥ x))‖ = _
  rw [norm_smul,norm_mul,norm_pow,norm_neg,norm_mul,Complex.norm_I,
    one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  norm_num
  ring_nf
  simp

/-- After this term the entire remainder is cubic uniformly over all pure inputs. -/
theorem rest (ht : 0 ≤ δ) (hs : δ ≤ 1/100) {x : QState (Fin 2)} (hx : Normalized x) :
    ‖toEuclidean_fromVec (tail (exponent off δ) *ᵥ (seed *ᵥ x))‖ ≤
      (2*δ)^3 * (2/9) := by
  have he : ‖exponent off δ‖ ≤ 2*δ := by
    rw [exponent_norm off ht,off_norm]
    linarith
  refine (l2_norm_mulVec_fromVec_le _ _).trans ?_
  rw [initialized hx,mul_one]
  exact (cubic (he.trans (by linarith only [hs]))).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) he 3) (by norm_num))

/-- Reverse triangle inequality on the prescribed zero-ancilla input. -/
theorem estimate (ht : 0 < δ) (hs : δ ≤ 1/100) {x : QState (Fin 2)} (hx : Normalized x) :
    δ^2/2 * (27/25) - (2*δ)^3 * (2/9) < ‖remainder δ x‖ := by
  let A := exponent off δ
  let v := seed *ᵥ x
  let z := toEuclidean_fromVec (((1/2:ℂ) • A^2) *ᵥ v)
  let y := toEuclidean_fromVec (tail A *ᵥ v)
  have h : remainder δ x = z + y := by
    change toEuclidean_fromVec ((NormedSpace.exp A - (1 + A)) *ᵥ v) = _
    rw [show NormedSpace.exp A - (1 + A) = (1/2:ℂ) • A^2 + tail A by
      unfold tail
      abel, Matrix.add_mulVec]
    rfl
  have hg : δ^2/2 * (27/25) < ‖z‖ := by
    dsimp only [z,v,A]
    rw [leading]
    exact mul_lt_mul_of_pos_left (lower hx) (by positivity)
  have hb : ‖z‖ - ‖y‖ ≤ ‖z + y‖ := by
    simpa only [norm_neg,sub_neg_eq_add] using norm_sub_norm_le z (-y)
  rw [h]
  have hy : ‖y‖ ≤ (2*δ)^3 * (2/9) := rest ht.le hs hx
  linarith only [hg,hy,hb]

end ResetExample

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
