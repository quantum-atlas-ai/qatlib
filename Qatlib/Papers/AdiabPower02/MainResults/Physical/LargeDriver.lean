/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.DriverDefect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Testing the driver hypothesis in Theorem 1 on an explicit family

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Foundations.OperatorErrors.OperatorError
open scoped Matrix.Norms.L2Operator
open Set Filter
variable {n r k b : ℕ} {T δ ε a s t : ℝ}


namespace Driver

variable {h f : Reg n → ℝ}

open scoped Topology

/-- Read a binary word and cap its value at n³ before doubling.
This polynomial-valued cost is independent of the selected grid size. -/
def large (x : Reg n) : ℝ := 2 * (min (Nat.ofBits x) (n^3):ℕ)

/-- A bounded problem with a unique minimum. -/
def small (x : Reg n) : ℝ := if x = ZeroStr n then 0 else 1/16

/-- Zero binary value characterizes the zero assignment. -/
theorem binary_zero (x : Reg n) : Nat.ofBits x = 0 ↔ x = ZeroStr n := by
  rw [← Nat.cast_eq_zero (R := ℝ),Gates.read_integer]
  constructor
  · intro he
    funext i
    have hi : (if x i then (2:ℝ)^i.val else 0) ≤ 0 := by
      refine le_trans ?_ he.le
      exact Finset.single_le_sum (f := fun j => if x j then (2:ℝ)^j.val else 0)
        (fun _ _ => by split <;> positivity) (Finset.mem_univ i)
    cases hx : x i
    · rfl
    · rw [hx,ite_eq_left rfl] at hi
      exact False.elim (not_lt.mpr hi (by positivity))
  · rintro rfl
    simp [ZeroStr]

/-- Both zero costs at the distinguished input and strict bounds elsewhere. -/
theorem conditions (hn : 0 < n) :
    large (ZeroStr n) = 0 ∧ small (ZeroStr n) = 0 ∧
      ∀ x : Reg n, x ≠ ZeroStr n →
        (1 ≤ large x ∧ large x ≤ 2*(n:ℝ)^3) ∧ small x = 1/16 := by
  refine ⟨by simp [large,(binary_zero _).mpr rfl],by simp [small],?_⟩
  intro x hx
  have hh : 1 ≤ min (Nat.ofBits x) (n^3) :=
    le_min (Nat.one_le_iff_ne_zero.mpr (mt (binary_zero x).mp hx)) (by exact pow_pos hn 3)
  have hl : (1:ℝ) ≤ (min (Nat.ofBits x) (n^3):ℕ) := by exact_mod_cast hh
  have hu : ((min (Nat.ofBits x) (n^3):ℕ):ℝ) ≤ (n:ℝ)^3 := by
    exact_mod_cast min_le_right (Nat.ofBits x) (n^3)
  exact ⟨by unfold large; constructor <;> linarith,ite_eq_right hx⟩

/-- Every representable positive step count through n³ has a bad eigenline. -/
theorem finite (hr : 0 < r) (hr' : r ≤ n^3) (hr'' : r < 2^n) :
    (5:ℝ)/6 ≤ ‖Gates.target (large (n := n)) small 1 -
      (adiabaticGateWord large small 1 r r).prod‖ := by
  apply robust hr (x := fun i => r.testBit i.val)
  · rw [large,Nat.ofBits_testBit,Nat.mod_eq_of_lt hr'',min_eq_left hr']
  · intro x
    unfold small
    split <;> norm_num

/-- Polynomially many binary labels fit in a sufficiently large register. -/
theorem fits : ∀ᶠ n : ℕ in atTop, n^3 < 2^n := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 3
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with n hn
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_lt_one (by positivity)] at hn
  exact_mod_cast hn

/-- At T=1 and d=1, the hypotheses on h printed on page 3 do not justify
the claimed O(n²) number of *these right-sampled phase factors*. This does
not rule out a different circuit, a different quadrature or a bounded driver. -/
theorem quadratic_fails (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 0 < r → (r:ℝ) ≤ C*(n:ℝ)^2 →
      (5:ℝ)/6 ≤ ‖Gates.target (large (n := n)) small 1 -
        (adiabaticGateWord large small 1 r r).prod‖ := by
  filter_upwards [fits,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)]
    with n hn hc
  intro r hr hs
  have he : (r:ℝ) ≤ (n:ℝ)^3 := hs.trans
    ((mul_le_mul_of_nonneg_right hc (sq_nonneg (n:ℝ))).trans_eq (by ring))
  have hh : r ≤ n^3 := by exact_mod_cast he
  exact finite hr hh (hh.trans_lt hn)

end Driver

end Qatlib.Papers.AdiabPower02.MainResults.Physical
