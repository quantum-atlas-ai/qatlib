/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rate bounds, scaling and limits for the physical size parameter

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

/-- The inverse cube root vanishes along the ordinary size filter. -/
theorem core_limit : Tendsto core atTop (𝓝 0) :=
  Oscillator.at_infinity fun _ hU => core_zero hU

/-- A converging real sequence is bounded on a tail. -/
theorem bounded_rate (h : Tendsto X atTop (𝓝 x)) : Rate 0 X :=
  rate_zero ((h.abs.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le)

/-- Any estimate of positive order implies convergence to zero. -/
theorem Rate.zero (h : Rate p X) (hp : 0 < p) : Tendsto X atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := h
  have ht := (core_limit.pow p).const_mul C
  rw [zero_pow hp.ne',mul_zero] at ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (by simpa only [Real.dist_eq,sub_zero] using h) ht

/-- Multiplication by a fixed coefficient. -/
theorem Rate.left (h : Rate p X) (x : ℝ) : Rate p (fun n => x*X n) := by
  simpa only [zero_add] using (constant_rate x).mul h

/-- Multiplication on the right by a fixed coefficient. -/
theorem Rate.right (h : Rate p X) (x : ℝ) : Rate p (fun n => X n*x) :=
  h.mul (constant_rate x)

/-- Any fixed nonnegative integer power of a rate estimate. -/
theorem Rate.pow (h : Rate p X) (k : ℕ) : Rate (p*k) (fun n => X n^k) := by
  induction k with
  | zero => simpa using constant_rate 1
  | succ k ih => simpa only [Nat.mul_succ,pow_succ] using ih.mul h

/-- Absolute values preserve the rate. -/
theorem Rate.abs (h : Rate p X) : Rate p (fun n => |X n|) :=
  h.le (Eventually.of_forall fun _ => (abs_abs _).le)

/-- A nonzero limiting denominator preserves the order. -/
theorem Rate.div (h : Rate p X) (hy : Tendsto Y atTop (𝓝 y)) (hn : y ≠ 0) :
    Rate p (fun n => X n/Y n) := by
  simpa only [div_eq_mul_inv,Nat.add_zero] using h.mul (bounded_rate (hy.inv₀ hn))

/-- Cancel a known power of the positive critical scale. -/
theorem rate_cancel (h : Rate (p+k) (fun n => core n^k*X n)) : Rate p X := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n hn
  have hp := pow_pos (core_pos n) k
  rw [abs_mul,abs_of_pos hp,pow_add,← mul_assoc,mul_comm (core n^k)] at hn
  exact le_of_mul_le_mul_right hn hp

/-- A positive-order error divided by a lower scale. -/
theorem Rate.divide_core (h : Rate (p+k) X) :
    Rate p (fun n => X n/core n^k) := by
  apply rate_cancel (k := k)
  exact h.congr (Eventually.of_forall fun _ => (mul_div_cancel₀ _ (pow_pos (core_pos _) k).ne').symm)

/-- Taking a square root of a positive upper bound on a square. -/
theorem rate_of_square (h : Rate (p+p) (fun n => X n^2)) : Rate p X := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨√C,sqrt_pos.mpr hC,?_⟩
  filter_upwards [h] with n hn
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (sqrt_nonneg _) (pow_pos (core_pos _) _).le)).mp
  rw [sq_abs,mul_pow,sq_sqrt hC.le,sq (core n^p),← pow_add]
  exact (le_abs_self _).trans hn

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
