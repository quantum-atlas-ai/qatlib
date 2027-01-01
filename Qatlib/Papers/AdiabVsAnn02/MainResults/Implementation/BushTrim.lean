/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushTails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transfer of full observables and moment bounds to the shorter interval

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
variable {L₁ L₂ : ℕ → ℕ} {U V W Y₁ Y₂ Z₁ Z₂ : ℕ → ℕ → ℝ}
variable {F₁ F₂ : ℕ → ℕ → ℝ × ℝ}

/-- Truncating a polynomial observable to the integer window changes the
sum by less than any fixed power, in the indicated cost units. -/
theorem Moments.trim (h : Moments I coord V) (hI : ∀ n, I n ≤ long n+1)
    (hJ : ∀ n, n ≤ J n) (hi : ∀ᶠ n in atTop, anchor n+J n ≤ I n)
    (g : Growth H) (p : ℕ) :
    Rate p (fun n => (∑ i ∈ range (I n), H n i*V n i) -
      ∑ i ∈ range (J n), H n (anchor n+i)*V n (anchor n+i)) := by
  refine ((h.grow hI g).tail hJ p).le ?_
  filter_upwards [h.nonneg,hi] with n hn hm
  rw [window_split hm (fun j => H n j*V n j),add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (le_abs_self _))
  exact sum_le_sum fun i ht => by
    rw [abs_mul,abs_of_nonneg (hn _ (mem_range.mp (mem_sdiff.mp ht).1))]

/-- Restriction of any positive array to the aligned interval,
with weights changed back to the physical coordinate. -/
theorem Moments.restrict (h : Moments I coord V) (hJ : ∀ n, J n ≤ n+1)
    (hi : ∀ᶠ n in atTop, anchor n+J n ≤ I n) :
    Moments J point (fun n i => V n (anchor n+i)) := by
  refine ⟨?_,fun k => ?_⟩
  · filter_upwards [h.nonneg,hi] with n hn hm i ht
    exact hn _ (by omega)
  obtain ⟨C,hC,hb⟩ := h.bound k
  refine ⟨2^k*C,by positivity,?_⟩
  filter_upwards [h.nonneg,hi,hb,aligned_weights] with n hn hm hv hw
  have he := (window_le (g := fun i => weightAt (coord n i)^k*V n i) hm
    (fun i ht => mul_nonneg (pow_pos (weight_pos _) _).le (hn i ht))).trans hv
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (show 0 ≤ (2:ℝ)^k by positivity))
  rw [mul_sum]
  refine sum_le_sum fun i hx => ?_
  have ht := mem_range.mp hx
  have hu := pow_le_pow_left₀ (weight_pos _).le
    (hw i (Nat.le_of_lt_succ (ht.trans_le (hJ _)))).2 k
  rw [mul_pow] at hu
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hu (hn _ (by omega))

/-- Reverse transfer of an interior sum. The array is only evaluated
on the physical interval, so contributions of boundary edges can be added separately. -/
theorem Moments.inner_sum (h : Moments J point V) (hJ : ∀ n, J n ≤ n+1) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      (∑ i ∈ range (J n), weightAt (aligned n i)^k*V n i) ≤ C := by
  obtain ⟨C,hC,hb⟩ := h.bound k
  refine ⟨2^k*C,by positivity,?_⟩
  filter_upwards [h.nonneg,hb,aligned_weights] with n hn hv hw
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (2:ℝ)^k))
  rw [mul_sum]
  refine sum_le_sum fun i hx => ?_
  have ht := mem_range.mp hx
  have hu := pow_le_pow_left₀ (weight_pos _).le
    (hw i (Nat.le_of_lt_succ (ht.trans_le (hJ _)))).1 k
  rw [mul_pow] at hu
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hu (hn _ ht)

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
