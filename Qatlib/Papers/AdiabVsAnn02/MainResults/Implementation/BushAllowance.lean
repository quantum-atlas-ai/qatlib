/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushPrediction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Boundedness of the correction and both squared error charges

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

/-- Any two polynomial weights give bounded expectations, on vertices and edges. -/
theorem SmoothSpin.effect (h : SmoothSpin long V) (hx : Growth U) (hy : Growth W) :
    Rate 0 (fun n => Correction.effect (long n) (U n) (W n) (V n)) :=
  (h.mass.total_bound (fun _ => le_rfl) hx).add
    (h.edges.total_bound (fun _ => Nat.le_succ _) hy)

/-- The same holds when both weights are squared. -/
theorem SmoothSpin.expense (h : SmoothSpin long V) (hx : Growth U) (hy : Growth W) :
    Rate 0 (fun n => Correction.expense (long n) (U n) (W n) (V n)) :=
  h.effect (hx.pow 2) (hy.pow 2)

/-- The selected comparison columns have the required moments. -/
theorem Centered.smooth (h : Centered S) (q : Bool) : SmoothSpin long (selectedVec S q) :=
  scalar_eigen h.regular q

/-- The signed multiplier on the kinetic edges is linear in position. -/
theorem kick_growth : Growth (fun n => kick (long n)) :=
  (constant_growth kineticSlope).mul coord_growth

/-- Equality between the two conventions for the uncentered perturbation. -/
theorem effect_raw (n : ℕ) (α : ℝ) (f : ℕ → ℝ) :
    effect n (fun i => adjust α (site n i)) (kick n) f =
      Correction.correction n α f := by
  rw [effect,Correction.correction,flux,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by rw [kick,mul_assoc]

/-- Boundedness in the selected eigenvector at the actual detuning. -/
theorem Centered.response (h : Centered S) (q : Bool) : Rate 0 (responseAt S q) := by
  refine ((h.smooth q).effect (adjust_growth h.near.bounded) kick_growth).congr ?_
  exact Eventually.of_forall fun _ => effect_raw _ _ _

/-- Uniform bound on the predicted physical level. -/
theorem Centered.predicted (h : Centered S) (q : Bool) : Rate 0 (Correction.predicted S q) := by
  have ht : Rate 0 (fun n => (comparison S n).val q) :=
    rate_zero (h.regular.mono fun _ hh => hh.absolute q)
  exact (ht.add (h.near.reference _)).add
    ((core_rate.lower (Nat.zero_le _)).mul (h.response q))

/-- The squared overlap with a selected eigenvector is bounded by the mass. -/
theorem SmoothSpin.overlap (h : SmoothSpin long V) (S : ℕ → ℝ) (q : Bool) :
    Rate 0 (fun n => dot (long n) (selectedVec S q n) (V n)^2) := by
  refine h.mass.sum.le ?_
  filter_upwards with n
  have ht := cauchy (long n) (selectedVec S q n) (V n)
  rw [selectedVec,(Correction.comparison S n).unit,one_mul] at ht
  rw [abs_of_nonneg (sq_nonneg _)]
  exact ht.trans (le_abs_self _)

/-- The coefficient of the quadratic error remains bounded on any comparison test. -/
theorem Centered.allowance (h : Centered S) (hv : SmoothSpin long V) (q : Bool) :
    Rate 0 (fun n => Correction.allowance S q n (V n)) := by
  have hh := (adjust_growth h.near.bounded).sub (h.response q).grow
  have hf := hv.expense hh kick_growth
  have hg := (h.smooth q).expense hh kick_growth
  exact (hf.add ((hv.overlap S q).mul hg)).left 6

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
