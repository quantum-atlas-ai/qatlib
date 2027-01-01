/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PowerShell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Summing the regularization error at arbitrary moment order

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

variable {j : ℕ} [NeZero n] [NeZero d]

/-- An individual mode retains enough inverse-radius decay to sum the shells. -/
theorem power_mode_error (hp : 0 < p) (h : n ≤ cutoff (d*p) j)
    (hr : 0 < r) {m : V n d} (hm : m ∈ skin n d r) :
    (energy m)⁻¹ ^ p - smooth j (point m)^p ≤
      p * (powerFactor d p / r)^d * ((n:ℝ)^(2*p) / (r:ℝ)^2) := by
  obtain ⟨h0,h1⟩ := mem_filter.mp hm
  have ht := power_taper h h0
  have he := inv_dispersion_le (NeZero.pos n) (mem_erase.mp h0).1
  have hl : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hx := scaled_range (point m)
  rw [h1] at ht he
  have hb := he.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity : 0 < (r:ℝ)^2)
    (by linarith [sq_nonneg (r:ℝ)]))
  have hz := (rest_pos h0).le
  refine (power_difference h0 j p).trans ?_
  refine mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (taper_range j hx.1 hx.2).1 ((le_div_iff₀ (by positivity)).mpr ht) d)
    (by positivity)) ?_ (by positivity) (by unfold powerFactor;positivity)
  refine (pow_le_pow_left₀ (inv_nonneg.mpr hz) hb p).trans ?_
  rw [div_pow,← pow_mul,← pow_mul]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ hl (show 2 ≤ 2*p by omega))

/-- A constant for both directions of the mesh comparison. -/
def powerBudget (d p : ℕ) : ℝ := 1 + 2 * p * (3 * powerFactor d p)^d

/-- Summing over the modes at one fixed positive integer radius. -/
theorem power_skin_error (hp : 0 < p) (h : n ≤ cutoff (d*p) j) (hr : 0 < r) :
    ∑ m ∈ skin n d r, ((energy m)⁻¹ ^ p - smooth j (point m)^p) ≤
      p * (3 * powerFactor d p)^d * (n:ℝ)^(2*p) * (1/(r:ℝ)^2) := by
  have ha : (0:ℝ) < r := by exact_mod_cast hr
  have hu := sum_le_sum (s:=skin n d r) fun _ hm => power_mode_error hp h hr hm
  rw [sum_const,nsmul_eq_mul] at hu
  refine hu.trans ((mul_le_mul_of_nonneg_right (skin_card hr) (by unfold powerFactor;positivity)).trans ?_)
  have hr' : ((3:ℝ)*r)^d * (powerFactor d p / r)^d = (3 * powerFactor d p)^d := by
    rw [← mul_pow,mul_assoc,mul_div_cancel₀ _ ha.ne']
  rw [← hr']
  exact le_of_eq (by ring)

/-- The total nonzero-mode error is at most a fixed multiple of n^(2p). -/
theorem power_residue (hp : 0 < p) (h : n ≤ cutoff (d*p) j) :
    ∑ m ∈ rest n d, ((energy m)⁻¹ ^ p - smooth j (point m)^p) ≤
      (powerBudget d p - 1) * (n:ℝ)^(2*p) := by
  have hm : ∀ m ∈ rest n d, maxNorm n m ∈ Ico 1 (n+1) := fun m h0 =>
    mem_Ico.mpr ⟨maxNorm_pos_of_ne_zero (mem_erase.mp h0).1,Nat.lt_succ_of_le (maxNorm_le_n m)⟩
  rw [← sum_fiberwise_of_maps_to hm]
  have hu := sum_le_sum (s:=Ico 1 (n+1)) (fun r hr =>
    power_skin_error hp h (mem_Ico.mp hr).1)
  rw [← mul_sum] at hu
  refine hu.trans ?_
  refine (mul_le_mul_of_nonneg_left (inv_sq_sum n) (by unfold powerFactor;positivity)).trans ?_
  exact le_of_eq (by unfold powerBudget;ring)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
