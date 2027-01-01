/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Reset.Damping
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The square-root lower bound for repeated resets

The error hypothesis uses the full diamond norm at the N sampling
times of Definition 3. In fact the last time alone is sufficient.
The bound is independent of the dimension of the reset environment.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Reset

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

variable {E N : ℕ}

/-- The exact endpoint channel of the amplitude damping process. -/
def endpoint := lindbladSemigroupMap damping (Real.log 2) (by positivity)

/-- Equal-step error criterion of Eq. (110) on [0,log 2]. The joint
Hamiltonian, initialized environmental coordinate and duration are fixed. -/
def Approximates (N : ℕ) (b : Fin E) (H : Joint 2 E) (u : ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ N →
    finiteDiamondNorm (stage b H u ^ j -
      lindbladSemigroupMap damping (j*Real.log 2/N) (by positivity)) ≤ ENNReal.ofReal (1/4)

/-- The local comparison system never approaches the maximally mixed
target on the excited-state test. -/
theorem pure_gap {G : Operator 2} (hG : G.IsHermitian) (u : ℝ) (N : ℕ) :
    1 ≤ ((closed G u ^ N) (blank 1) - endpoint (blank 1)).traceNorm := by
  have he : endpoint (blank 1) = (1/2:ℂ) • (1 : Operator 2) := half_life
  rw [he,← power_scalar hG u N (1/2),← map_sub,power_norm hG]
  exact mixed_distance

/-- The final-time test already forces a strictly positive quadratic
budget, even if the joint Hamiltonian has norm smaller than one. -/
theorem final_budget (b : Fin E) {H : Joint 2 E} (hH : H.IsHermitian) (hn : ‖H‖ ≤ 1)
    {u : ℝ} (hu : 0 ≤ u)
    (h : finiteDiamondNorm (stage b H u ^ N - endpoint) ≤ ENNReal.ofReal (1/4)) :
    3/16 ≤ N * u^2 := by
  obtain ⟨G,hG,_,he⟩ := local_iterate b hH hn
  have hb := he u hu N (blank 1)
  have hc := test (by norm_num : (0:ℝ) ≤ 1/4) h (blank 1)
  rw [LinearMap.sub_apply,excitation_norm,mul_one] at hc
  rw [excitation_norm,mul_one] at hb
  let X := (stage b H u ^ N) (blank 1)
  let Y := (closed G u ^ N) (blank 1)
  let Z := endpoint (blank 1)
  have ht := (Qatlib.Papers.RepeatedLind23.MainResults.Collision.triangle (X-Z) (X-Y)).trans
    (add_le_add hc hb)
  rw [show (X-Z)-(X-Y) = Y-Z by abel] at ht
  have hq := (pure_gap hG u N).trans ht
  linarith

/-- Theorem 4. Every N-stage quarter-precision discretization has
total Hamiltonian time at least √N/4, with arbitrary ancillary size. -/
theorem cost (hN : 0 < N) (b : Fin E) {H : Joint 2 E} (hH : H.IsHermitian)
    (hn : ‖H‖ = 1) {u : ℝ} (hu : 0 ≤ u) (h : Approximates N b H u) :
    Real.sqrt N / 4 ≤ N * u := by
  have hf := h N hN le_rfl
  have ht : (N:ℝ)*Real.log 2/N = Real.log 2 :=
    mul_div_cancel_left₀ _ (by positivity)
  have he : finiteDiamondNorm (stage b H u ^ N - endpoint) ≤ ENNReal.ofReal (1/4) := by
    unfold endpoint
    simpa only [ht] using hf
  have hb := final_budget b hH hn.le hu he
  have hq := mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ N)
  have hs : (Real.sqrt N/4)^2 ≤ ((N:ℝ)*u)^2 := by
    rw [div_pow,Real.sq_sqrt (by positivity),mul_pow]
    nlinarith
  exact le_of_sq_le_sq hs (by positivity)

end Qatlib.Papers.LindbladSim16.MainResults.Reset
