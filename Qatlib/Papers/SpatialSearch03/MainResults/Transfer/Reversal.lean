/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.AmplifiedReadout
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Inverting the optional amplified walk instruction by instruction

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

/-- Exchange each walk and its inverse, exchange both ancillary
rotations, and retain the two reflections. -/
def opposite (k : Fin 6) : Fin 6 :=
  match k.val with
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2
  | _ => k

/-- The inverse labels are paired. -/
theorem opposite_twice (k : Fin 6) : opposite (opposite k) = k := by
  fin_cases k <;> rfl

/-- A walk or inverse-walk instruction has the same time charge
as its opposite. -/
theorem opposite_call (k : Fin 6) : decide ((opposite k).val < 2) = decide (k.val < 2) := by
  fin_cases k <;> rfl

/-- One real rotation followed by its transpose, for either orientation. -/
theorem undo_rotation {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (c s : ℂ) (h : c^2+s^2 = 1) (v : H × H) :
    (c • (c • v.1 - s • v.2) + s • (s • v.1 + c • v.2),
      -s • (c • v.1 - s • v.2) + c • (s • v.1 + c • v.2)) = v := by
  apply Prod.ext
  · change c • _ + s • _ = v.1
    calc
      _ = (c^2+s^2) • v.1 := by module
      _ = _ := by rw [h,one_smul]
  · change -s • _ + c • _ = v.2
    calc
      _ = (c^2+s^2) • v.2 := by module
      _ = _ := by rw [h,one_smul]

/-- The seed reflection is its own inverse. -/
theorem seed_twice {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : H) (he : ‖e‖ = 1) (v : H) :
    let u := -v + ((2:ℂ)*inner ℂ e v) • e
    (-u) + ((2:ℂ)*inner ℂ e u) • e = v := by
  dsimp only
  rw [inner_add_right,inner_neg_right,inner_smul_right,inner_self_eq_norm_sq_to_K,he]
  norm_num
  module

/-- The phase flip about an idempotent projection is involutive. -/
theorem phase_twice {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : H →L[ℂ] H) (hp : ∀ v, P (P v) = P v) (v : H) :
    let u := v-(2:ℂ) • P v
    u-(2:ℂ) • P u = v := by
  dsimp only
  rw [map_sub,map_smul,hp]
  module

end Qatlib.Papers.SpatialSearch03.MainResults.Transfer
