/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushUnder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The low root reduction preserves the ordered level to mesh accuracy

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

/-- The scalar amplitudes obtained by pointwise projection. -/
def projected (S : ℕ → ℝ) (F : ℕ → ℕ → ℝ × ℝ) (n : ℕ) := lower n (S n) (F n)

/-- The norm defect of projection is of fourth order, uniformly over
these selected low tests. -/
theorem Low.defect (h : Low q S F₁) (hs : Centered S) :
    Rate 4 (fun n => 1-mass₁ n (projected S F₁ n)) := by
  have hu := ((power_rate 4).div (hs.near.limit.const_sub 1) (sub_pos.mpr split_in.2).ne').mul
    (hs.energy q)
  apply hu.le
  filter_upwards [h.unit,h.cost,hs.safe] with n hm ht hn
  conv_lhs => rw [projected,← hm,abs_of_nonneg (sub_nonneg.mpr (lower_mass _ _ _))]
  exact (projection_loss hn _).trans ((mul_le_mul_of_nonneg_left ht
    (div_nonneg (by positivity) (sub_nonneg.mpr hn.inside.2.le))).trans (le_abs_self _))

/-- The low physical test provides an upper estimate on its projected
scalar energy. -/
theorem Low.compare (h : Low q S F₁) (hs : Centered S) :
    Under (fun n => scalarCost n (S n) (projected S F₁ n)) (levelAt q S) := by
  obtain ⟨C,hC,hc⟩ := turn_bound hs
  have hm := (h.defect hs).lower (by decide : 2 ≤ 4)
  have he := (((power_rate 2).mul (hs.energy q)).add (hm.left (4*C))).add
    ((power_rate 2).left (C^2))
  refine he.under ?_
  filter_upwards [hs.safe,hc,h.unit,h.cost] with n hn ht hu hv
  have hh := projection_cost hn hC.le ht (F₁ n)
  rw [hu] at hh
  unfold projected
  unfold Oscillator.mesh at hh
  linarith only [hh,hv,mul_le_mul_of_nonneg_left hv (sq_nonneg (core n))]

/-- Conversely, the additional energy for following the moving local
ground vector is bounded by the mesh times the scalar mass. -/
theorem lift_compare (hs : Centered S) (hm : Rate 0 (fun n => mass₁ n (U n))) :
    Under (fun n => form n (S n) reserveAt (lift n (S n) (U n)))
      (fun n => scalarCost n (S n) (U n)) := by
  have ht : Rate 2 (fun n => turn n (S n)) :=
    ((core_rate.div (hs.near.limit.const_sub 1) (sub_pos.mpr split_in.2).ne').pow 2).left 8
  refine ((ht.left 2).mul hm).under ?_
  filter_upwards [eventually_ge_atTop 1,hs.near.inside] with n hn hu
  exact sub_le_iff_le_add'.mpr (lift_cost hn hu reserveAt _)

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
