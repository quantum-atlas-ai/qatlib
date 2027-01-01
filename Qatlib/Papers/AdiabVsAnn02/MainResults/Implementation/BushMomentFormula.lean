/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushTracking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite-to-limit formula for the second coefficient of each level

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

/-- First variation of one unshifted level in terms of its energy, quadratic
parameter and signed raw position moments. -/
def functional (a E : ℝ) (m : ℕ → ℝ) :=
  fifthTerm*m 5+thirdTerm*time a*m 3+secondTerm*m 2+linearTerm*(time a)^2*m 1+
    kineticSlope*(E*m 1-fourthPower*m 5-a*m 3+Hermite.bias*m 2)

/-- The second coefficient of one level on the limiting variational problem. -/
def secondary (a : ℝ) (q : Bool) :=
  functional a (Hermite.energy q a) (limitMoment a q)

/-- The second coefficient at the unique optimizing detuning. -/
def nextGap := secondary target true-secondary target false

/-- The level correction in terms of the finite position moments. -/
def actualMoment (S : ℕ → ℝ) (q : Bool) (n k : ℕ) :=
  moment (long n) k (selectedVec S q n)

/-- The exact identity on the finite auxiliary matrix including the
residual from discrete summation by parts. -/
theorem response_eq (S : ℕ → ℝ) (q : Bool) (n : ℕ) :
    responseAt S q n =
      functional (parameter S n) ((comparison S n).val q) (actualMoment S q n)-
        kineticSlope*fluxError (long n) (selectedVec S q n) := by
  have ht : State (long n) (parameter S n) ((comparison S n).val q) (selectedVec S q n) :=
    (comparison S n).state q
  have hz : time (parameter S n) = detune S n := time_value _
  rw [responseAt,Correction.correction,adjust_moment,ht.flux,functional,hz]
  unfold actualMoment
  ring

/-- The inverse change from the quadratic parameter to detuning is linear. -/
theorem Tracks.time (h : Tracks Z X Y) :
    Tracks Z (fun n => Hermite.time (X n)) (fun n => Hermite.time (Y n)) := by
  simpa only [Hermite.time,div_eq_mul_inv] using h.mul (tracks_const Z secondPower⁻¹)

/-- Each term of the raw moment formula preserves the prescribed scale. -/
theorem track_functional (ha : Tracks Z X Y) (he : Tracks Z A B)
    (hm : ∀ k, Tracks Z (fun n => U n k) (fun n => V n k)) :
    Tracks Z (fun n => functional (X n) (A n) (U n))
      (fun n => functional (Y n) (B n) (V n)) := by
  have h₅ := (tracks_const Z fifthTerm).mul (hm 5)
  have h₃ := ((tracks_const Z thirdTerm).mul ha.time).mul (hm 3)
  have h₂ := (tracks_const Z secondTerm).mul (hm 2)
  have h₁ := ((tracks_const Z linearTerm).mul ha.time.square).mul (hm 1)
  have hx := (((he.mul (hm 1)).sub ((tracks_const Z fourthPower).mul (hm 5))).sub
    (ha.mul (hm 3))).add ((tracks_const Z Hermite.bias).mul (hm 2))
  exact (((h₅.add h₃).add h₂).add h₁).add ((tracks_const Z kineticSlope).mul hx)

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
