/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Transfer.Undo
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Global phase through the inverse amplification program

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
We examine the reverse preparation proposed in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Transfer

open Finset Filter Resolvent Matrix
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n]

open Qatlib.Concepts.AmplitudeCore.AmplifyCore
open Qatlib.Concepts.AmplitudeCore.AmplifyCore.ExactAmplification
open Qatlib.Concepts.AmplitudeCore.AmplifyCore.zoo_amplitude_amplification_known_a_exact
open scoped InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
variable (A : X ≃ₗᵢ[ℂ] X) (e : X) (P : X →L[ℂ] X)

/-- Each instruction commutes with complex scalar multiplication
of the complete register and flag pair. -/
theorem step_smul (r : ℝ) (k : Fin 6) (z : ℂ) (v : X × X) :
    ExactAmplification.step A e P r k (z • v) =
      z • ExactAmplification.step A e P r k v := by
  fin_cases k <;> apply Prod.ext <;>
    simp [ExactAmplification.step,inner_smul_right] <;> module

/-- An arbitrary global phase can be moved through the entire
circuit independently of the chosen instruction order. -/
theorem execute_smul (r : ℝ) (L : List (Fin 6)) (z : ℂ) (v : X × X) :
    execute A e P r L (z • v) = z • execute A e P r L v := by
  induction L generalizing v with
  | nil => rfl
  | cons k L ih =>
    change execute A e P r L (ExactAmplification.step A e P r k (z • v)) =
      z • execute A e P r L (ExactAmplification.step A e P r k v)
    rw [step_smul,ih]

/-- Invert exact transfer of a ray without having to initialize its
global phase. -/
theorem undo_ray (he : ‖e‖ = 1) (hp : ∀ v, P (P v) = P v)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (L : List (Fin 6)) {z : ℂ} (hz : ‖z‖ = 1)
    {v : X × X} (hv : ExactAmplification.run A e P r L = z • v) :
    execute A e P r (backward L) v = z⁻¹ • (e,0) := by
  have hx : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz];exact one_ne_zero)
  have hu := undo_list A e P he hp hr hr' L (e,0)
  change execute A e P r (backward L) (ExactAmplification.run A e P r L) = _ at hu
  rw [hv,execute_smul] at hu
  rw [← hu,inv_smul_smul₀ hx]

end Qatlib.Papers.SpatialSearch03.MainResults.Transfer
