/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Equilibrium layers at a spike

The transition at temperature 1/log 3 on p. 9 of arXiv:quant-ph/0201031v1
concerns all layers on the wrong side of n/4. We keep the spike in both
the numerator and the normalizing constant. The exponential test uses
the unperturbed binomial weights at the critical temperature.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Spike.Equilibrium

open Finset
open scoped Classical
variable {m w : ℕ} {x : ℝ}

/-- Unmodified binomial layer for a unit uphill probability x. -/
def plain (m w : ℕ) (x : ℝ) : ℝ := (Nat.choose (4*m) w : ℝ) * x^w

/-- Actual layer, including the exceptional energy in Eq. (32). -/
def layer (m w : ℕ) (x : ℝ) : ℝ :=
  if w = m then (Nat.choose (4*m) w : ℝ) * x^(4*m) else plain m w x

/-- At x = exp(−1/τ) this is exactly the weight used by the paper. -/
theorem layer_eq (m w : ℕ) (τ : ℝ) :
    layer m w (Real.exp (-(1/τ))) = spikeBoltzmannWeight (4*m) τ w := by
  unfold layer plain spikeBoltzmannWeight boltzmannWeight
  split
  · rename_i h
    subst w
    rw [spikeCost_four_mul,← Real.exp_nat_mul]
    congr 2
    ring
  · rename_i h
    rw [spikeCost_off _ _ (by omega),← Real.exp_nat_mul]
    congr 2
    ring

/-- Weight interval opposite the expected concentration. The exceptional
point is included in each tail. -/
def wrong (m w : ℕ) (x : ℝ) : Prop :=
  (1 ≤ 3*x ∧ w ≤ m) ∨ (3*x ≤ 1 ∧ m ≤ w)

/-- Binomial tilt centered at the spike. -/
def majorant (m w : ℕ) (x : ℝ) := (3*x)^m * plain m w (1/3)

/-- Raising the energy at a single layer cannot increase any mass. -/
theorem layer_le (hx : x ∈ Set.Icc (0:ℝ) 1) (m w : ℕ) : layer m w x ≤ plain m w x := by
  unfold layer plain
  split
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx.1 hx.2 (by omega)) (by positivity)
  · exact le_rfl

/-- The tilted weight dominates the entire opposite tail, and also
bounds the loss in normalization caused by the spike itself. -/
theorem tilt_le (hx : 0 ≤ x) (h : wrong m w x) : plain m w x ≤ majorant m w x := by
  have hu : (3*x)^w ≤ (3*x)^m := by
    rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact pow_le_pow_right₀ h₁ h₂
    · exact pow_le_pow_of_le_one (by positivity) h₁ h₂
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hu
    (by unfold plain; positivity : 0 ≤ plain m w (1/3)))
  unfold plain
  rw [mul_left_comm,← mul_pow]
  congr 2
  ring

/-- Binomial normalization including all physical layers. -/
theorem plain_sum (m : ℕ) (x : ℝ) :
    ∑ w ∈ range (4*m+1), plain m w x = (1+x)^(4*m) := by
  rw [add_comm (1:ℝ),add_pow]
  refine sum_congr rfl fun i _ => ?_
  simp [plain,mul_comm]

/-- Ratio of tilted and unperturbed normalizing constants per four bits. -/
def rate (x : ℝ) := (3*x)*(4/3)^4 / (1+x)^4

/-- The exponential rate is strictly below one on either side of the
critical temperature. -/
theorem rate_lt (hx : 0 ≤ x) (hne : 3*x ≠ 1) : rate x < 1 := by
  rw [rate,div_lt_one (by positivity)]
  have he : 27*(1+x)^4 - 256*x = (3*x-1)^2 * (3*x^2+14*x+27) := by ring
  have hp := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    (by positivity : 0 < 3*x^2+14*x+27)
  linarith

/-- Closed form for the total tilted mass. -/
theorem majorant_sum (m : ℕ) (hx : 0 ≤ x) :
    ∑ w ∈ range (4*m+1), majorant m w x = rate x^m * (1+x)^(4*m) := by
  unfold majorant rate
  rw [← mul_sum,plain_sum,pow_mul,pow_mul,← mul_pow,← mul_pow]
  congr 1
  field_simp
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Spike.Equilibrium
