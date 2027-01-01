/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.ReturnSeries
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Recovering return-count coefficients from a finite integer polynomial

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

/-- Evaluate the first r coefficients of a nonnegative integer polynomial
at a positive base. Each coefficient below that base fits in one digit. -/
def walkPack (b r : ℕ) (f : ℕ → ℕ) := ∑ j ∈ range r, f j * b^j

/-- Low digits depend only on the corresponding coefficients of the polynomial. -/
theorem walkPack_prefix {m b : ℕ} (h : r ≤ m) (f : ℕ → ℕ) :
    walkPack b m f ≡ walkPack b r f [MOD b^r] := by
  induction m, h using Nat.le_induction with
  | base => exact Nat.ModEq.refl _
  | succ m hm ih =>
    have hd : b^r ∣ f m * b^m :=
      dvd_mul_of_dvd_right (pow_dvd_pow b hm) _
    have he := ih.add (Nat.modEq_zero_iff_dvd.mpr hd)
    simpa only [walkPack,sum_range_succ,add_zero] using he

/-- Successive digits never generate a carry under the coefficient bound. -/
theorem walkPack_lt {b : ℕ} (r : ℕ) (f : ℕ → ℕ) (h : ∀ j < r, f j < b) :
    walkPack b r f < b^r := by
  induction r with
  | zero => simp [walkPack]
  | succ r ih =>
    have ha := ih fun j hj => h j (by omega)
    rw [walkPack,sum_range_succ,pow_succ']
    refine (Nat.add_lt_add_right ha _).trans_le ?_
    rw [← one_add_mul]
    exact Nat.mul_le_mul_right _ (by have := h r (Nat.lt_succ_self _);omega)

/-- Kernel arithmetic can extract a coefficient once the truncated value
has been checked modulo the next power of the base. -/
theorem walkPack_digit {x b k : ℕ} (f : ℕ → ℕ) (hb : 0 < b)
    (hc : ∀ j ≤ k, f j < b) (h : x ≡ walkPack b (k+1) f [MOD b^(k+1)]) :
    x / b^k % b = f k := by
  have ht := walkPack_lt (b:=b) (k+1) f (fun j hj => hc j (by omega))
  have hp := walkPack_lt (b:=b) k f (fun j hj => hc j hj.le)
  rw [← Nat.mod_mul_right_div_self,← pow_succ,h, Nat.mod_eq_of_lt ht]
  unfold walkPack at hp ⊢
  rw [sum_range_succ,Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt hp,zero_add]

/-- Modular equality is stable under finite summation. -/
theorem walkPack_sum {b : ℕ} (r : ℕ) {f g : ℕ → ℕ} (h : ∀ j < r, f j ≡ g j [MOD b]) :
    (∑ j ∈ range r, f j) ≡ (∑ j ∈ range r, g j) [MOD b] := by
  induction r with
  | zero => simp [Nat.ModEq]
  | succ r ih =>
    rw [sum_range_succ,sum_range_succ]
    exact (ih fun j hj => h j (by omega)).add (h r (by omega))

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
