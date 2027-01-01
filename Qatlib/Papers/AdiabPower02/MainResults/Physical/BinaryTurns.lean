/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.Turns
public import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rounding a cost phase to finitely many binary output bits

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator
variable {n m r k b : ℕ} {T δ ε a s t : ℝ}


namespace Gates

open Real

/-- Value of a little-endian binary fraction as a number of turns. -/
def fraction (x : Reg b) := (Nat.ofBits x : ℝ)/(2:ℝ)^b

/-- The angular contribution of the i-th output bit. -/
def place (i : Fin b) := (2:ℝ)^i.val/(2:ℝ)^b

/-- Bit significance is bounded by a full turn. -/
theorem place_mem (i : Fin b) : place i ∈ Set.Icc (0:ℝ) 1 := by
  unfold place
  refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
  exact pow_le_pow_right₀ (by norm_num) i.isLt.le

/-- Expand the binary integer against the selected bit weights. -/
theorem read_integer (x : Reg b) :
    (Nat.ofBits x:ℝ) = ∑ i, if x i then (2:ℝ)^i.val else 0 := by
  induction b with
  | zero => simp [Nat.ofBits]
  | succ b ih =>
    rw [Nat.ofBits_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,ih,
      Fin.sum_univ_succ,Finset.mul_sum,add_comm]
    congr 1
    · cases h : x 0 <;> simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Function.comp_apply,Fin.val_succ,pow_succ]
      split <;> ring

/-- The one-bit phases add to the required binary fraction. -/
theorem expand (x : Reg b) :
    fraction x = ∑ i, if x i then place i else 0 := by
  rw [fraction,read_integer,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by split <;> simp [place]

/-- A concrete rounding rule. Only the fractional part matters, including
for negative energies and negative angles. -/
def quantize (b : ℕ) (x : ℝ) : Reg b :=
  fun i => (⌊Int.fract x * (2:ℝ)^b⌋₊).testBit i.val

/-- Circular precision is stated up to one integer number of turns. -/
def Accurate (y : Reg b) (x : ℝ) :=
  ∃ k : ℤ, |fraction y + k - x| ≤ 1/(2:ℝ)^b

/-- A b-bit rounded name exists for every real phase. This is a precision
statement and makes no claim about computing real numbers. -/
theorem rounded (b : ℕ) (x : ℝ) : Accurate (quantize b x) x := by
  let j := ⌊Int.fract x * (2:ℝ)^b⌋₊
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  have hp : 0 < (2:ℝ)^b := by positivity
  have he : (j:ℝ) ≤ Int.fract x * 2^b := Nat.floor_le (mul_nonneg h0 hp.le)
  have hj : j < 2^b := by
    have : (j:ℝ) < 2^b := he.trans_lt (mul_lt_of_lt_one_left hp h1)
    exact_mod_cast this
  have hf : fraction (quantize b x) = (j:ℝ)/2^b := by
    change (Nat.ofBits (fun i : Fin b => j.testBit i.val):ℝ)/2^b = _
    rw [Nat.ofBits_testBit,Nat.mod_eq_of_lt hj]
  refine ⟨⌊x⌋,?_⟩
  rw [hf,show (j:ℝ)/2^b + ⌊x⌋ - x = (j:ℝ)/2^b - Int.fract x by
    rw [Int.fract]; ring,abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hp).mpr he)),neg_sub,
    sub_le_iff_le_add,← add_div,le_div_iff₀ hp]
  exact (Nat.lt_floor_add_one _).le.trans_eq (add_comm _ _)

/-- A circular phase error gives a bound on the complex entry itself. -/
theorem Accurate.chord {y : Reg b} {x : ℝ} (h : Accurate y x) :
    ‖turn (fraction y) - turn x‖ ≤ 2*π/(2:ℝ)^b := by
  obtain ⟨k,hk⟩ := h
  have hb := (Gates.chord _ _).trans (mul_le_mul_of_nonneg_left hk
    (by positivity : 0 ≤ 2*π))
  rwa [turn_add,turn_int,mul_one,mul_one_div] at hb

end Gates

end Qatlib.Papers.AdiabPower02.MainResults.Physical
