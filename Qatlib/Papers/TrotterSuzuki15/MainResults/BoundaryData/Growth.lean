/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.Orders
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Order-dependent comparison of both physical cost scales
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}
open EvenCore
variable {q : ℕ} {z : Hilbert 1}


namespace Order
variable {c : ℕ → ℝ} {a b X Y : ℝ}


/-- Leading coefficient in the number of segments before
rounding at a fixed order. -/
def factor (c : ℕ → ℝ) (k : ℕ) := (2*(c k+1))^rate k

/-- Twice the leading coefficient in the pulse count. -/
def scale (c : ℕ → ℝ) (k : ℕ) := 8*5^k * factor c k

/-- Each order exponent is positive. -/
theorem rate_pos (k : ℕ) : 0 < rate k := by unfold rate; positivity

/-- The exponent is decreasing in the chosen recursion index. -/
theorem rate_anti : Antitone rate := by
  intro i j h
  unfold rate
  gcongr

/-- The dimensionless exponents can be made arbitrarily small. -/
theorem small_rate (ha : 0 < a) : ∃ k : ℕ, rate k < a := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/a)
  rw [div_lt_iff₀ ha] at hk
  refine ⟨k,?_⟩
  rw [rate,div_lt_iff₀ (by positivity),Nat.cast_succ]
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- The multiplicative overhead before rounding is at least
one for every nonnegative error constant. -/
theorem factor_ge (hc : 0 < c k) : 1 ≤ factor c k :=
  Real.one_le_rpow (by linarith) (rate_pos _).le

/-- Each individual cost coefficient is positive. -/
theorem scale_pos (hc : 0 < c k) : 0 < scale c k := by
  have hf := zero_lt_one.trans_le (factor_ge hc)
  unfold scale
  positivity

/-- Integer segment count between the unscaled root and
twice the scaled root whenever the physical scales exceed one. -/
theorem blocks_bound (hc : 0 < c k) (hx : 1 ≤ X) (hy : 1 ≤ Y) :
    Y*X^rate k ≤ (blocks c X Y k:ℝ) ∧
    (blocks c X Y k:ℝ) ≤ 2*factor c k*(Y*X^rate k) := by
  have hx₀ := zero_lt_one.trans_le hx
  have hy₀ := zero_lt_one.trans_le hy
  have h₀ : 1 ≤ Y*X^rate k := one_le_mul_of_one_le_of_one_le hy
    (Real.one_le_rpow hx (rate_pos k).le)
  have h₁ := le_mul_of_one_le_left (zero_le_one.trans h₀) (factor_ge hc)
  have h₂ : 1 ≤ factor c k*(Y*X^rate k) := h₀.trans h₁
  have he : Y*orderRoot k (2*(c k+1)*X) = factor c k*(Y*X^rate k) := by
    change Y*(2*(c k+1)*X)^rate k = _
    rw [Real.mul_rpow (by positivity) hx₀.le,factor,mul_left_comm]
  rw [blocks,he,Nat.cast_max,Nat.cast_one,mul_assoc]
  refine ⟨h₁.trans ((Nat.le_ceil _).trans (le_max_right _ _)),max_le (by linarith) ?_⟩
  exact (Nat.ceil_lt_add_one (zero_le_one.trans h₂)).le.trans (by linarith)

/-- The true pulse count lies between the stated scales with
the complete order-dependent block charge retained. -/
theorem cost_bound (hc : 0 < c k) (hx : 1 ≤ X) (hy : 1 ≤ Y) :
    4*5^k*(Y*X^rate k) ≤ (cost c X Y k:ℝ) ∧
    (cost c X Y k:ℝ) ≤ scale c k*(Y*X^rate k) := by
  obtain ⟨hl,hu⟩ := blocks_bound hc hx hy
  rw [cost,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,mul_comm (blocks c X Y k:ℝ)]
  refine ⟨mul_le_mul_of_nonneg_left hl (by positivity),?_⟩
  exact (mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 4*5^k by positivity)).trans_eq
    (by unfold scale; ring)

end Order

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
