/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexConservation
public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexHigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Why a fixed jumping rate cannot yield high success

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

namespace Simplex

variable {i j l o p q : Label m} {u v w z : Vertex m}

/-- At small rates the test against a whole row controls the marked
amplitude uniformly over all real times. -/
theorem trapped_low (hm : 0 < m) (u : Vertex m) (t : ℝ) (h : |γ| ≤ 2/(m:ℝ)) :
    ‖walk (search u γ) t (start m) u‖ ≤ 5*ρ m := by
  have he := test_amplitude (hermitian _ _) u t (start_norm hm) (club_norm hm u.1)
    (initial_energy hm u γ) (test_club hm u γ)
  have hp := rho_pos hm
  rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at he
  have hl : |γ| ≤ 2*(ρ m)^2 := by rwa [rho_sq,mul_one_div]
  apply le_of_mul_le_mul_left _ hp
  linarith

/-- Off resonance the test at the mark itself is stronger. -/
theorem trapped_high (hm : 0 < m) (u : Vertex m) (t : ℝ) (h : 2/(m:ℝ) < |γ|) :
    ‖walk (search u γ) t (start m) u‖ ≤ 3*ρ m := by
  have he := test_amplitude (hermitian _ _) u t (start_norm hm) (ket_norm u)
    (initial_energy hm u γ) (test_ket u γ)
  rw [Complex.norm_real,Real.norm_eq_abs] at he
  obtain ⟨q,hq,hb,hg⟩ := adjust hm h
  have hn : (0:ℝ) < m := by exact_mod_cast hm
  have hs : (ρ m)^2 * Real.sqrt m = ρ m := by
    rw [sq,mul_assoc,show ρ m * Real.sqrt m = 1 from inv_mul_cancel₀ (by positivity),mul_one]
  have hz := mul_le_mul_of_nonneg_left he (abs_nonneg q)
  rw [← mul_assoc,← abs_mul,mul_comm q,hq,abs_one,one_mul,mul_add,
    ← mul_assoc |q|,← abs_mul,mul_comm q] at hz
  have hp := rho_pos hm
  have hr : (ρ m)^2 ≤ ρ m := by nlinarith [rho_le hm]
  have ha := mul_le_mul_of_nonneg_right hb (sq_nonneg (ρ m))
  have hc := mul_le_mul_of_nonneg_right hg (Real.sqrt_nonneg (m:ℝ))
  linarith

/-- Uniform probability bound for every time-independent choice of γ.
Increasing the duration alone cannot substitute for changing the rate. -/
theorem single_rate (hm : 0 < m) (u : Vertex m) (γ t : ℝ) :
    ‖walk (search u γ) t (start m) u‖^2 ≤ 25/(m:ℝ) := by
  have he : ‖walk (search u γ) t (start m) u‖ ≤ 5*ρ m := by
    rcases le_or_gt |γ| (2/(m:ℝ)) with h|h
    · exact trapped_low hm u t h
    · linarith [trapped_high hm u t h,rho_pos hm]
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans_eq ?_
  rw [mul_pow,rho_sq,mul_one_div]
  norm_num

/-- Even when γ and the observation time are chosen separately at
each size, every fixed-rate search has vanishing success. -/
theorem necessity (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, ∀ (u : Vertex m) (γ t : ℝ),
      ‖walk (search u γ) t (start m) u‖^2 < a := by
  have hs := (tendsto_natCast_atTop_atTop.const_div_atTop (25:ℝ)).eventually_lt_const ha
  exact (hs.and (eventually_gt_atTop 0)).mono fun m h u γ t =>
    (single_rate h.2 u γ t).trans_lt h.1

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
