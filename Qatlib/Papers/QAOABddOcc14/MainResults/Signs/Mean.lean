/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Signs.Pair
public import Qatlib.Papers.QAOABddOcc14.MainResults.Readout.Difference
import Mathlib.Tactic.Push

@[expose] public section

/-!
# Exact mean on the random-sign ensemble in Equations (46)–(50)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Signs

variable {n : ℕ}

open Readout Incidence
open Real (pi)
open scoped BigOperators

variable {T : Finset (Triple n)} {p q : Triple n}

/-- On a fixed input string the dependence on the signs is confined to
the surviving neighbourhood. -/
theorem signal_local (hp : p ∈ T) (γ : ℝ) (ε : T → Bool) :
    signal (ofAssign T ε) γ p = 𝔼 x : Basis n, partialSignal p γ x (near T p) ε := by
  have he : p ∈ presentTriples (ofAssign T ε) := by rw [present]; exact hp
  unfold signal
  simp_rw [change_split he,present]
  rfl

/-- Equation (49) for a fixed triple. The exponent counts neighbours
with one common site and omits two-site overlaps. -/
theorem equation49 (hp : p ∈ T) (γ : ℝ) :
    (𝔼 ε : T → Bool, signal (ofAssign T ε) γ p) =
      Real.sin γ * Real.cos γ ^ (near T p).card := by
  simp_rw [signal_local hp]
  rw [Finset.expect_comm]
  have h (x : Basis n) := sign_average γ x hp (near T p)
    (Finset.filter_subset _ _) (self_notMem T p)
  simp only [h,Fintype.expect_const]

/-- The sign-distribution average from (46) uses the uniform weight per
assignment, independently of the quantum measurement law. -/
theorem mean_uniform (T : Finset (Triple n)) (γ β : ℝ) :
    meanExp T γ β = 𝔼 ε : T → Bool, qaoaExp (ofAssign T ε) γ β := by
  rw [meanExp,← Finset.mul_sum,assignWeight,Fintype.expect_eq_sum_div_card,div_eq_inv_mul]
  simp

/-- The exact sign average, with one exponent for each present clause. -/
theorem exact_mean (T : Finset (Triple n)) (γ : ℝ) :
    meanExp T (-γ) (pi/4) =
      1/2 * ∑ p ∈ T, Real.sin γ * Real.cos γ ^ (near T p).card := by
  rw [mean_uniform]
  simp_rw [physical,present]
  rw [← Finset.mul_expect,Finset.expect_sum_comm]
  exact congrArg ((1/2 : ℝ) * ·) (Finset.sum_congr rfl (fun _ hp => equation49 hp γ))

end Qatlib.Papers.QAOABddOcc14.MainResults.Signs
