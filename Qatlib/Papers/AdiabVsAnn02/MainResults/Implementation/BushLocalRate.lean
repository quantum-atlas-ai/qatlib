/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushMoving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Second correction and mesh-order remainder near the limiting optimum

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

/-- The scalar second coefficient as a function of the quadratic parameter. -/
def variation (a : ℝ) := secondary a true-secondary a false

/-- An expansion with a moving detuning. It controls the true gap
along any path whose scaled offset tends to the limiting optimizer. -/
theorem Centered.expansion (h : Centered S) :
    Rate 2 (fun n => bushGapAt n (S n)/core n-
      Hermite.separation (parameter S n)-core n*variation (parameter S n)) := by
  have he := ((h.scalar_rate true).sub (h.scalar_rate false)).lower (by decide : 2 ≤ 4)
  have hb := (core_rate.mul ((h.secondary_rate true).sub
    (h.secondary_rate false))).lower (by decide : 2 ≤ 1+2)
  refine (((h.finite_gap).add he).add hb).congr ?_
  filter_upwards with n
  rw [variation,Hermite.separation,delta]
  ring

/-- Displacement from the unique minimizing quadratic coefficient. -/
def deviationAt (S : ℕ → ℝ) (n : ℕ) := parameter S n-target

/-- Lipschitz variation of the second coefficient at the optimizer.
It follows from the real finite-spin comparisons for the individual moments. -/
theorem Centered.secondary (h : Centered S) (q : Bool) :
    Tracks (deviationAt S) (fun n => Correction.secondary (parameter S n) q)
      (fun _ => Correction.secondary target q) := by
  have ha : Tracks (deviationAt S) (parameter S) (fun _ => target) :=
    ⟨h.near.parameter,constant_rate _,1,zero_lt_one,Eventually.of_forall fun _ => by
      rw [one_mul];exact le_rfl⟩
  have he : Tracks (deviationAt S) (fun n => Hermite.energy q (parameter S n))
      (fun _ => Hermite.energy q target) := by
    refine ⟨rate_zero (h.band.mono fun _ hh => band_abs hh q),
      constant_rate _,1,zero_lt_one,?_⟩
    filter_upwards [h.band] with n hn
    rw [one_mul]
    exact band_lipschitz target_band hn q
  have hm (k : ℕ) : Tracks (deviationAt S) (fun n => limitMoment (parameter S n) q k)
      (fun _ => limitMoment target q k) := by
    have hp := norm_pos k
    refine ⟨rate_zero (h.band.mono fun _ hh => limitMoment_bound hh q k),
      constant_rate _,14*normCap k,by positivity,?_⟩
    filter_upwards [h.band] with n hn
    rw [deviationAt,abs_sub_comm (parameter S n)]
    exact moment_lipschitz hn target_band q k
  exact track_functional (U := fun n => limitMoment (parameter S n) q)
    (V := fun _ => limitMoment target q) ha he hm

/-- The two moment comparisons combine without the common energy origin. -/
theorem Centered.changes (h : Centered S) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      |variation (parameter S n)-nextGap| ≤ C* |deviationAt S n| :=
  ((h.secondary true).sub (h.secondary false)).diff

/-- At the fixed optimizing offset both coefficients are constant. -/
theorem fixed_expansion :
    Rate 2 (fun n => bushGapAt n (windowAt n best)/core n-leading-core n*nextGap) := by
  refine trial_centered.expansion.congr ?_
  filter_upwards with n
  have hh : parameter (fun n => windowAt n best) n = target := by
    rw [parameter,detune,offset_window,target]
  rw [hh,target_value]
  rfl

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
