/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushScaleRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The longer spin contains the entire interval of physical positions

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

/-- The position times the critical scale is bounded at every physical node. -/
theorem point_cap (hi : i ≤ n) : core n* |point n i| ≤ 1 := by
  have hu := pos_range hi
  rw [← abs_of_pos (core_pos n),← abs_mul]
  change |distance n i| ≤ _
  rw [distance_eq]
  exact abs_le.mpr ⟨by linarith only [hu.2,center_in.1],by linarith only [hu.1,center_in.2]⟩

/-- Every sequence of physical positions vanishes after multiplication by
the finer spatial scale. -/
theorem physical_shrinks (I : ℕ → ℕ) (hi : ∀ n, I n ≤ n) :
    Tendsto (fun n => Oscillator.mesh n*point n (I n)) atTop (𝓝 0) := by
  apply Rate.zero (p := 1) _ (by decide)
  apply core_rate.le
  filter_upwards with n
  rw [abs_mul,abs_of_pos (mesh_pos _),abs_of_pos (core_pos _),Oscillator.mesh,sq,mul_assoc]
  exact mul_le_of_le_one_right (core_pos _).le (point_cap (hi _))

/-- The extra shift due to the outer half mesh and the fixed pivot. -/
def edgeShift (n : ℕ) := width*Oscillator.mesh n/Hermite.radius (long n)

/-- This term tends to zero even before exploiting the diverging size. -/
theorem edgeShift_zero : Tendsto edgeShift atTop (𝓝 0) := by
  apply Rate.zero (p := 2) _ (by decide)
  apply ((power_rate 2).left width).le
  filter_upwards with n
  have hh := width_pos
  have hp := mesh_pos n
  have hu : 1 ≤ Hermite.radius (long n) := one_le_sqrt.mpr (mark_ge _)
  rw [edgeShift,abs_of_pos (div_pos (mul_pos hh hp) (radius_pos _))]
  exact (div_le_self (mul_pos hh hp).le hu).trans (le_abs_self _)

/-- Exact expressions for the two ends in the uniformly bounded coordinates. -/
theorem outer_sites (n : ℕ) :
    Oscillator.mesh n*site (long n) 0 =
      -width*spanRatio n+edgeShift n+pivot*Oscillator.mesh n ∧
    Oscillator.mesh n*site (long n) (long n) =
      width*spanRatio n-edgeShift n+pivot*Oscillator.mesh n := by
  have hp := radius_pos (long n)
  have ht := radius_sq (long n)
  unfold N at ht
  simp only [site,Hermite.location,Hermite.node,Nat.cast_zero,spanRatio,edgeShift]
  constructor
  · field_simp
    linarith only [congrArg (· * (width*Oscillator.mesh n)) ht]
  field_simp
  linarith only [congrArg (· * (width*Oscillator.mesh n)) ht]

/-- Strict containment of the physical coordinate interval in the larger spin. -/
theorem contains :
    ∀ᶠ n in atTop, site (long n) 0 < point n 0 ∧ point n n < site (long n) (long n) := by
  have hm := ((power_rate 2).zero (by decide)).const_mul pivot
  rw [mul_zero] at hm
  have hl := (((radius_limit.const_mul (-width)).add edgeShift_zero).add hm).congr
    (fun n => (outer_sites n).1.symm)
  have hr := (((radius_limit.const_mul width).sub edgeShift_zero).add hm).congr
    (fun n => (outer_sites n).2.symm)
  have hw := width_pos
  have hu := hl.eventually_lt (physical_shrinks (fun _ => 0) Nat.zero_le) (by
    rw [add_zero,add_zero]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hw) (by positivity))
  have hv := (physical_shrinks id (fun _ => le_rfl)).eventually_lt hr (by
    rw [add_zero,sub_zero];positivity)
  exact (hu.and hv).mono fun n hn =>
    ⟨lt_of_mul_lt_mul_left hn.1 (mesh_pos n).le,lt_of_mul_lt_mul_left hn.2 (mesh_pos n).le⟩

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
