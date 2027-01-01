/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushWindowState
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Control of bonds crossing the physical boundary after zero extension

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

/-- The inverse fourth power of the physical scale bounds every auxiliary
stiffness coefficient, up to a uniform constant. -/
theorem stiffness_max :
    ∀ᶠ n in atTop, ∀ i, i < long n → stiffness (long n) i*core n^4 ≤ 2 := by
  filter_upwards [step_floor] with n hn i hi
  obtain ⟨hp,hc⟩ := stiffness_bounds hi
  have he : spacing (long n) width^2 = stepRatio n^2*core n^4 := by
    rw [matched,mul_pow,Oscillator.mesh]
    ring
  rw [he] at hc
  linarith only [hc,mul_le_mul_of_nonneg_right hn
    (mul_nonneg hp (pow_pos (core_pos n) 4).le)]

/-- On every omitted bond the coordinate weight itself controls the stiffness.
This includes the two bonds meeting a boundary of the physical window. -/
theorem outer_stiffness :
    ∀ᶠ n in atTop, ∀ i, i < long n → i ∉ window n n →
      stiffness (long n) i ≤ (2/margin^4)*weightAt (coord n i)^4 := by
  filter_upwards [exterior,stiffness_max] with n hn hm i hi hu
  have ht := pow_le_pow_left₀ margin_pos.le (hn n le_rfl i hu) 4
  rw [mul_pow] at ht
  have hp := (stiffness_bounds hi).1
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos margin_pos _)]
  refine (mul_le_mul_of_nonneg_left ht hp).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hm i hi) (pow_pos (weight_pos _) _).le

/-- Polynomial weights at adjacent sites are comparable with a constant
independent of the length and distance to the origin. -/
theorem coord_neighbor (n i : ℕ) :
    weightAt (coord n i) ≤ 2*weightAt (coord n (i+1)) := by
  have hs := spacing_small (long n)
  have hh : |coord n (i+1)-coord n i| ≤ 1 := by
    rw [coord,site_step,abs_of_pos (spacing_pos _ width_pos)]
    exact hs
  linarith only [(abs_le.mp (weight_step hh)).1,weight_ge (coord n (i+1))]

/-- On exterior links higher mass moments suffice to control the derivative
even for a vector with a jump to zero at the boundary. -/
theorem exterior_charge (k : ℕ) (g : ℕ → ℝ)
    (ht : stiffness (long n) i ≤ (2/margin^4)*weightAt (coord n i)^4) :
    weightAt (coord n i)^k*(stiffness (long n) i*(g (i+1)-g i)^2) ≤
      (4/margin^4*2^(k+4))*(weightAt (coord n i)^(k+4)*g i^2+
        weightAt (coord n (i+1))^(k+4)*g (i+1)^2) := by
  have hp := weight_pos (coord n i)
  have hd := margin_pos
  have he : (g (i+1)-g i)^2 ≤ 2*(g i^2+g (i+1)^2) := by
    linarith only [sq_nonneg (g i+g (i+1))]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul ht he (sq_nonneg _) (by positivity))
    (pow_pos hp k).le).trans ?_
  have h₀ := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := k+4) (by norm_num : (1:ℝ) ≤ 2))
    (mul_nonneg (pow_pos hp (k+4)).le (sq_nonneg (g i)))
  have h₁ := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hp.le (coord_neighbor n i) (k+4)) (sq_nonneg (g (i+1)))
  rw [mul_pow] at h₁
  have hz := add_le_add h₀ h₁
  simp only [pow_add,div_eq_mul_inv] at hz ⊢
  linarith only [mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (margin^4)⁻¹)]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
