/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushAnchor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform position error and equivalence of the two polynomial weights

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

/-- Over the entire physical chain the accumulated mismatch of the two
steps is still below a fixed multiple of the physical mesh. -/
theorem position_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ i, i ≤ n →
      |aligned n i-point n i| ≤ C*Oscillator.mesh n := by
  obtain ⟨C,hC,h⟩ := mesh_rate
  refine ⟨1+C,by positivity,?_⟩
  filter_upwards [anchor_close,h] with n hn hm i hi
  have hx : |aligned n 0-point n 0| ≤ Oscillator.mesh n := by
    exact abs_le.mpr ⟨by linarith only [hn.2,matched_le n],
      by linarith only [hn.1,mesh_pos n]⟩
  have ht : (i:ℝ) ≤ N n := (show (i:ℝ) ≤ n by exact_mod_cast hi).trans
    (le_add_of_nonneg_right zero_le_one)
  have hu : i*core n^6 ≤ Oscillator.mesh n := by
    refine (mul_le_mul_of_nonneg_right ht (pow_pos (core_pos _) _).le).trans ?_
    rw [show (6:ℕ) = 3+3 from rfl,pow_add,← mul_assoc,core_cube,one_mul]
    exact pow_le_pow_of_le_one (core_pos _).le (core_le_one _) (by decide : 2 ≤ 3)
  rw [affine]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i)]
  linarith only [hx,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) i),
    mul_le_mul_of_nonneg_left hu hC.le]

/-- A polynomially weighted version of the mesh error. -/
theorem aligned_error : Spread 2 (fun n i => aligned n i-point n i) := by
  obtain ⟨C,hC,h⟩ := position_uniform
  refine ⟨0,C,hC,?_⟩
  filter_upwards [h] with n hn i hi
  rw [pow_zero,mul_one]
  exact hn i hi

/-- The matched coordinate is polynomially controlled. -/
theorem aligned_bound : Spread 0 aligned :=
  ((aligned_error.lower (by decide : 0 ≤ 2)).add point_spread).congr
    (Eventually.of_forall fun _ _ _ => sub_add_cancel _ _)

/-- Uniform coalescence of the two coordinates on the shorter interval. -/
theorem aligned_close :
    ∀ᶠ n in atTop, ∀ i, i ≤ n → |aligned n i-point n i| ≤ 1 := by
  obtain ⟨C,_,h⟩ := position_uniform
  have ht := ((power_rate 2).left C).zero (by decide)
  filter_upwards [h,ht.eventually (gt_mem_nhds zero_lt_one)] with n hn hm i hi
  exact (hn i hi).trans hm.le

/-- Both moment weights are comparable on the interval used for transfer. -/
theorem aligned_weights : ∀ᶠ n in atTop, ∀ i, i ≤ n →
    weightAt (aligned n i) ≤ 2*weightAt (point n i) ∧
    weightAt (point n i) ≤ 2*weightAt (aligned n i) := by
  filter_upwards [aligned_close] with n hn i hi
  obtain ⟨hl,hu⟩ := abs_le.mp (weight_step (hn i hi))
  constructor
  · linarith only [hu,weight_ge (point n i)]
  linarith only [hl,weight_ge (aligned n i)]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
