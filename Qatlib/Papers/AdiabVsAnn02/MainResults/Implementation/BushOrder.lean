/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushMomentLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform error estimates in powers of the critical scale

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

/-- Scalar bounds in powers of the inverse cube root of n+1.
Constants may depend on the sequence under study but never on its index. -/
def Rate (p : ℕ) (X : ℕ → ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, |X n| ≤ C*core n^p

/-- A fixed upper bound is an estimate of order zero. -/
theorem rate_zero (h : ∀ᶠ n in atTop, |X n| ≤ C) : Rate 0 X := by
  refine ⟨|C|+1,by positivity,?_⟩
  filter_upwards [h] with n hn
  rw [pow_zero,mul_one]
  exact hn.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

/-- Drop the zeroth power in a uniform estimate. -/
theorem Rate.bound (h : Rate 0 X) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, |X n| ≤ C := by
  simpa only [Rate,pow_zero,mul_one] using h

/-- Direct estimate of a constant sequence. -/
theorem constant_rate (x : ℝ) : Rate 0 (fun _ => x) :=
  rate_zero (C := |x|) (Eventually.of_forall fun _ => le_rfl)

/-- The selected scale is of first order. -/
theorem core_rate : Rate 1 core :=
  ⟨1,zero_lt_one,Eventually.of_forall fun n => by rw [abs_of_pos (core_pos _),pow_one,one_mul]⟩

/-- Bounds for the exact powers, in particular the mesh. -/
theorem power_rate (k : ℕ) : Rate k (fun n => core n^k) :=
  ⟨1,zero_lt_one,Eventually.of_forall fun _ => by rw [abs_of_pos (pow_pos (core_pos _) _),one_mul]⟩

/-- A rate passes to any sequence with smaller absolute value. -/
theorem Rate.le (h : Rate p X) (e : ∀ᶠ n in atTop, |Y n| ≤ |X n|) : Rate p Y := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,(e.and h).mono fun _ hh => hh.1.trans hh.2⟩

/-- Pointwise equality on a tail preserves the rate. -/
theorem Rate.congr (h : Rate p X) (e : ∀ᶠ n in atTop, X n = Y n) : Rate p Y :=
  h.le (e.mono fun _ hh => by rw [hh])

/-- Lowering the order is safe since the critical scale never exceeds one. -/
theorem Rate.lower (h : Rate p X) (hle : k ≤ p) : Rate k X := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,h.mono fun i hi => hi.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (core_pos i).le (core_le_one i) hle) hC.le

/-- The sum of two errors of the same order. -/
theorem Rate.add (h : Rate p X) (k : Rate p Y) : Rate p (fun n => X n+Y n) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,k⟩ := k
  refine ⟨C+D,add_pos hC hD,?_⟩
  filter_upwards [h,k] with n hx hy
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

/-- The difference of two errors of the same order. -/
theorem Rate.sub (h : Rate p X) (k : Rate p Y) : Rate p (fun n => X n-Y n) := by
  have he : Rate p (fun n => -Y n) := k.le (Eventually.of_forall fun _ => (abs_neg _).le)
  simpa only [sub_eq_add_neg] using h.add he

/-- Multiplication adds orders with no change of variable. -/
theorem Rate.mul (h : Rate p X) (g : Rate k Y) : Rate (p+k) (fun n => X n*Y n) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,g⟩ := g
  refine ⟨C*D,mul_pos hC hD,?_⟩
  filter_upwards [h,g] with n hx hy
  rw [abs_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul hx hy (abs_nonneg _) (mul_pos hC (pow_pos (core_pos n) _)).le

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
