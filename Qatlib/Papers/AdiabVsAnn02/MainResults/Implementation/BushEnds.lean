/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushLocalModel
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushTension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A global polynomial bound for the potential error at either end of the physical grid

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
open Bifurcation
variable {W V : ℝ → ℝ → ℝ}

/-- Each of the two layers adjacent to a boundary still has a half-unit
buffer in the original zero-count coordinate. -/
theorem half_buffer (hi : i ≤ n) :
    1/(2*N n) ≤ pos n i ∧ 1/(2*N n) ≤ 1-pos n i := by
  have hn := size_pos n
  have ht : (i:ℝ) ≤ n := by exact_mod_cast hi
  constructor <;> rw [pos] <;> field_simp
  · linarith only [ht]
  unfold N
  linarith only [Nat.cast_nonneg (α := ℝ) i]

/-- A common buffer on the two coordinates bounds the geometric mean below. -/
theorem buffer (ha : 0 < a) (h : a ≤ u ∧ a ≤ 1-u) : a ≤ Critical.span u := by
  exact (le_sqrt ha.le (mul_nonneg (ha.le.trans h.1) (ha.le.trans h.2))).mpr
    (by rw [sq];exact mul_le_mul h.1 h.2 ha.le (ha.le.trans h.1))

/-- Away from a given interior strip, three powers of scaled position
dominate the entire spin length. -/
theorem far_size (he : 0 < ε) (hi : ε ≤ |Oscillator.center-pos n i|) :
    N n ≤ (1/ε^3)*scaleAt n i^3 := by
  have hh : ε ≤ core n*scaleAt n i := by
    rw [← distance_eq,distance,abs_mul,abs_of_pos (core_pos _)] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (core_pos _).le)
  have hw := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hh 3) (size_pos n).le
  rw [mul_pow,← mul_assoc,core_cube,one_mul] at hw
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (pow_pos he _)]
  exact hw

/-- Uniformity through all sites; no interior cutoff is hidden in the
inverse span used in the finite diagonal correction. -/
theorem inverse_span : Spread 0 (fun n i => (Critical.span (pos n i))⁻¹) := by
  let ε := min Oscillator.center (1-Oscillator.center)/2
  have he : 0 < ε := half_pos (lt_min center_in.1 (sub_pos.mpr center_in.2))
  have h₁ : ε*2 ≤ Oscillator.center := by unfold ε;rw [div_mul_cancel₀ _ two_ne_zero];exact min_le_left _ _
  have h₂ : ε*2 ≤ 1-Oscillator.center := by unfold ε;rw [div_mul_cancel₀ _ two_ne_zero];exact min_le_right _ _
  refine ⟨3,ε⁻¹+2*(1/ε^3),by positivity,Eventually.of_forall fun n i hi => ?_⟩
  have hp := span_pos (pos_range hi)
  have hu := scaleAt_pos n i
  rw [abs_of_pos (inv_pos.mpr hp),pow_zero,mul_one,add_mul]
  rcases le_total |Oscillator.center-pos n i| ε with h|h
  · obtain ⟨hl,hr⟩ := abs_le.mp h
    have hv := buffer he (u := pos n i) ⟨by linarith only [h₁,hr],by linarith only [h₂,hl]⟩
    exact le_add_of_le_of_nonneg ((inv_anti₀ he hv).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (scaleAt_ge _ _)))) (by positivity)
  have hn := size_pos n
  have hh := buffer (by positivity : 0 < 1/(2*N n)) (half_buffer hi)
  have ht := one_div_le_one_div_of_le (by positivity) hh
  rw [one_div_one_div,one_div] at ht
  exact le_add_of_nonneg_of_le (by positivity) (ht.trans
    (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (far_size he h) zero_le_two))

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
