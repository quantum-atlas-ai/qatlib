/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushMomentFormula
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Replacing the finite matrix coefficients by scalar quantities at the varying detuning

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {X Y Z S A B : ℕ → ℝ} {I J : ℕ → ℕ} {H G₁ G₂ : ℕ → ℕ → ℝ}
variable {C M : ℝ} {r₁ r₂ : ℕ}
variable {L₁ L₂ : ℕ → ℕ} {U V W Y₁ Y₂ Z₁ Z₂ : ℕ → ℕ → ℝ}
variable {F₁ F₂ : ℕ → ℕ → ℝ × ℝ}

/-- The two exact energy definitions differ by order four uniformly even
when the quadratic coefficient moves with the matrix size. -/
theorem Centered.scalar_rate (h : Centered S) (q : Bool) :
    Rate 4 (fun n => (comparison S n).val q-Hermite.energy q (parameter S n)) := by
  refine (long_rate.left (2*defectCap)).le ?_
  filter_upwards [h.band,long_top.eventually ready] with n ha hn
  rw [mul_one_div]
  exact (hn.rate ha (comparison S n) q).trans (le_abs_self _)

/-- Fourth-order consistency of each fixed moment on the matched grids. -/
theorem Centered.moment_rate (h : Centered S) (q : Bool) (k : ℕ) :
    Rate 4 (fun n => actualMoment S q n k-limitMoment (parameter S n) q k) := by
  refine (long_rate.left (momentCap k)).le ?_
  filter_upwards [h.band,long_top.eventually ready] with n ha hn
  rw [mul_one_div]
  exact (hn.moment_rate ha (comparison S n) q k).trans (le_abs_self _)

/-- Replacement of the entire first functional, including the product
of energy and position expectation. -/
theorem Centered.functional_rate (h : Centered S) (q : Bool) :
    Rate 4 (fun n => functional (parameter S n) ((comparison S n).val q)
      (actualMoment S q n)-secondary (parameter S n) q) := by
  have he : Rate 0 (fun n => (comparison S n).val q) :=
    rate_zero (h.regular.mono fun _ hh => hh.absolute q)
  have hf : Rate 0 (fun n => Hermite.energy q (parameter S n)) :=
    rate_zero (h.band.mono fun _ hh => band_abs hh q)
  have hm (k : ℕ) : Rate 0 (fun n => actualMoment S q n k) :=
    rate_zero (C := normCap k) (h.regular.mono fun _ hh => hh.moment_bound q k)
  have ht (k : ℕ) : Rate 0 (fun n => limitMoment (parameter S n) q k) :=
    rate_zero (h.band.mono fun _ hh => limitMoment_bound hh q k)
  exact (track_functional (U := actualMoment S q) (V := fun n => limitMoment (parameter S n) q)
    (tracks_self _ h.near.parameter) (tracks_power he hf (h.scalar_rate q))
    (fun k => tracks_power (hm k) (ht k) (h.moment_rate q k))).rate

/-- Second coefficient of each scaled level up to the mesh error from
the remaining discrete kinetic terms. -/
theorem Centered.secondary_rate (h : Centered S) (q : Bool) :
    Rate 2 (fun n => responseAt S q n-secondary (parameter S n) q) := by
  have hh := ((h.smooth q).flux_error).left kineticSlope
  refine (((h.functional_rate q).lower (by decide : 2 ≤ 4)).sub hh).congr ?_
  exact Eventually.of_forall fun _ => by rw [response_eq];ring

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
