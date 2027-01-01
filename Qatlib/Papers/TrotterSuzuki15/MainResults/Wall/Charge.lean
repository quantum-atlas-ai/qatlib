/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Resolution
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.OrderFactor
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform cubic upper control of the claimed complexity scale
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}
open scoped Real
variable {u : Test δ} {a b : ℝ} {z : Ambient}
open SourceTermCount
variable {p r : ℕ} {s y M L : ℝ}

/-- The exact expression inside (5), with two active terms and
the measured structure maximum of this basis. -/
def charge (p : ℕ) (y ε : ℝ) := eq5Bound p 2 (Trajectory.rowMax rows) y clock ε

/-- The dependence on the precision and the height occurs solely
in the order factor at ratio y t / ε. -/
theorem charge_formula (p : ℕ) (hy : 0 ≤ y) (he : 0 < ε) :
    charge p y ε = (2:ℝ)^(2+1/(p:ℝ))*clock*Trajectory.orderFactor p (y*clock/ε) := by
  have ht : 0 < clock := by linarith [clock_range.1]
  rw [charge,beta,eq5Bound,Trajectory.orderFactor,Real.div_rpow (by positivity) he.le,
    Real.mul_rpow hy ht.le,Real.rpow_add ht,Real.rpow_one]
  ring

/-- The fixed time and summand prefactor stays in [1/2,8]
uniformly over positive order parameters. -/
theorem two_prefactor (hp : 0 < p) :
    1/2 ≤ (2:ℝ)^(2+1/(p:ℝ))*clock ∧ (2:ℝ)^(2+1/(p:ℝ))*clock ≤ 8 := by
  have h₁ : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hs : (1:ℝ) ≤ 2+1/(p:ℝ) := by linarith [show 0 < (1:ℝ)/p by positivity]
  have ht : 0 < clock := by linarith [clock_range.1]
  refine ⟨clock_range.1.trans (le_mul_of_one_le_left ht.le
    (Real.one_le_rpow (by norm_num) (by linarith))),?_⟩
  refine (mul_le_of_le_one_right (by positivity) clock_range.2).trans ?_
  have he : 2+1/(p:ℝ) ≤ 3 := by
    linarith [(div_le_one₀ (by positivity : (0:ℝ) < p)).mpr h₁]
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) he).trans_eq (by norm_num)

/-- The coefficient of a convenient uniform cubic upper bound. -/
def coefficientCost (p : ℕ) : ℝ := 8*(5:ℝ)^(2*p)*(16*cap)

/-- At every fixed order, the asserted charge grows at most
cubically in the resolution parameter. -/
theorem charge_upper (hp : 0 < p) (hs : 1 ≤ s) (hy : 0 ≤ y) (he : 0 < ε)
    (hr : 1 ≤ y*clock/ε) (hu : y*clock/ε ≤ 16*cap*s^6) :
    charge p y ε ≤ coefficientCost p*s^3 := by
  have hc := cap_one
  have h₁ : (1:ℝ) ≤ p := by exact_mod_cast hp
  have ha : 1/(2*(p:ℝ)) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hq : (y*clock/ε)^(1/(2*(p:ℝ))) ≤ 16*cap*s^3 := by
    refine (Real.rpow_le_rpow_of_exponent_le hr ha).trans ?_
    rw [← Real.sqrt_eq_rpow]
    have hc' := zero_lt_one.trans_le cap_one
    have hs' := zero_lt_one.trans_le hs
    refine (Real.sqrt_le_iff).mpr ⟨by positivity,hu.trans ?_⟩
    rw [mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith : 16*cap ≤ (16*cap)^2) (by positivity)
  rw [charge_formula p hy he,Trajectory.orderFactor,coefficientCost]
  have h₀ := zero_lt_one.trans_le hr
  exact (mul_le_mul (two_prefactor hp).2 (mul_le_mul_of_nonneg_left hq (by positivity))
    (by positivity) (by norm_num)).trans_eq (by ring)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
