/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Recursion.Primitive
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Relative coordinates for an arbitrary addressed comparison query
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.General

open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Finset

variable {n k : ℕ} {ι : Type*}

/-- The sign of a comparison at address `x` with hidden threshold `j`. -/
def sign (x j : Fin n) : ℂ := if x < j then -1 else 1

/-- Index the thresholds by the cyclic displacement from one address. -/
def relative [NeZero n] (x : Fin n) : Fin n ≃ Fin n where
  toFun r := x-r
  invFun j := x-j
  left_inv r := sub_sub_cancel x r
  right_inv j := sub_sub_cancel x j

/-- The sign from cyclic wrap cancels the alternating root factor.
This identity also holds at the two end addresses. -/
theorem wrap (x j : Fin n) (t : ℕ) {z : ℂ} (hz : z^n = (-1:ℂ)^t) :
    sign x j ^ t * z^(x-j).val = z^x.val * (z^j.val)⁻¹ := by
  have hn : z ≠ 0 := by
    intro he
    rw [he, zero_pow (by have := x.isLt;omega : n ≠ 0)] at hz
    exact (pow_ne_zero t (by norm_num : (-1:ℂ) ≠ 0)) hz.symm
  rw [← div_eq_mul_inv,eq_div_iff (pow_ne_zero j.val hn),mul_assoc,← pow_add]
  have hv := Fin.intCast_val_sub_eq_sub_add_ite x j
  by_cases h : x < j
  · rw [ite_eq_right (not_le.mpr h)] at hv
    rw [show (x-j).val + j.val = n+x.val by omega,pow_add,hz,sign,ite_eq_left h,
      ← mul_assoc,← mul_pow]
    norm_num
  · rw [ite_eq_left (le_of_not_gt h)] at hv
    rw [show (x-j).val + j.val = x.val by omega,sign,ite_eq_right h,one_pow,one_mul]

/-- The `i`th coordinate across all input states in the query frame.
Each basis label can use its own address, including repeated addresses. -/
def row (a : ι → Fin n) (F : Fin n → QState ι) (t : ℕ) (i : ι) (r : Fin n) : ℂ :=
  sign (a i) (a i-r) ^ t * F (a i-r) i

/-- Inverse Fourier sum over the unknown input, before dividing by
the square root of the number of inputs. -/
def wave (F : Fin n → QState ι) (z : ℂ) (i : ι) : ℂ :=
  ∑ j, F j i * (z^j.val)⁻¹

/-- At the transition roots the local polynomial differs from the
input Fourier sum only by a phase determined by the address. -/
theorem row_eval [NeZero n] (a : ι → Fin n) (F : Fin n → QState ι) (t : ℕ) (i : ι)
    {z : ℂ} (hz : z^n = (-1:ℂ)^t) :
    tiPolyEval (row a F t i) z = z^(a i).val * wave F z i := by
  rw [tiPolyEval,wave,mul_sum]
  refine Fintype.sum_equiv (relative (a i)) _ _ fun r => ?_
  change sign (a i) (a i-r) ^ t * F (a i-r) i * z^r.val =
    z^(a i).val * (F (a i-r) i * (z^(a i-r).val)⁻¹)
  have h := wrap (a i) (a i-r) t hz
  rw [sub_sub_cancel] at h
  rw [mul_left_comm (z^_) (F _ _),← h]
  ring

end Qatlib.Papers.OrderedSearch06.MainResults.General
