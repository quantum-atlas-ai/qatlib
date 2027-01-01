/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushGrowthClass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Arbitrarily high-order tail estimates on the translated finite interval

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

/-- A polynomial weight preserves control of all moments. -/
theorem Moments.grow (h : Moments I coord V) (hI : ∀ n, I n ≤ long n+1) (g : Growth H) :
    Moments I coord (fun n i => |H n i| * V n i) := by
  obtain ⟨k,C,hC,hg⟩ := g
  refine ⟨h.nonneg.mono fun _ hh _ hi => mul_nonneg (abs_nonneg _) (hh _ hi),fun l => ?_⟩
  obtain ⟨D,hD,hd⟩ := h.bound (l+k)
  refine ⟨C*D,mul_pos hC hD,?_⟩
  filter_upwards [hd,hg,h.nonneg] with n hn hm hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn hC.le)
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have ht := mem_range.mp hi
  have he := hm i (Nat.le_of_lt_succ (ht.trans_le (hI n)))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (hp i ht))
    (pow_pos (weight_pos _) _).le).trans_eq ?_
  rw [pow_add]
  ring

/-- The total of a signed polynomial weight against a controlled mass is bounded. -/
theorem Moments.total_bound (h : Moments I coord V) (hI : ∀ n, I n ≤ long n+1) (g : Growth H) :
    Rate 0 (fun n => ∑ i ∈ range (I n), H n i*V n i) := by
  refine (h.grow hI g).sum.le ?_
  filter_upwards [h.nonneg] with n hn
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (le_abs_self _))
  exact sum_le_sum fun _ hi => by rw [abs_mul,abs_of_nonneg (hn _ (mem_range.mp hi))]

/-- The omitted sites and links cost less than any prescribed fixed power.
The degree used in the moment bound is increased before taking the limit. -/
theorem Moments.tail (h : Moments I coord V) (hJ : ∀ n, n ≤ J n) (p : ℕ) :
    Rate p (fun n => ∑ i ∈ range (I n) \ window n (J n), V n i) := by
  obtain ⟨C,hC,hb⟩ := h.bound p
  have hp := pow_pos margin_pos p
  refine ⟨C/margin^p,div_pos hC hp,?_⟩
  filter_upwards [h.nonneg,hb,exterior] with n hn ht he
  have hh := pow_pos (core_pos n) p
  have h₁ (i : ℕ) (hi : i ∈ range (I n)) :=
    mul_nonneg (pow_pos (weight_pos (coord n i)) p).le (hn _ (mem_range.mp hi))
  rw [abs_of_nonneg (sum_nonneg fun i hi => hn _ (mem_range.mp (mem_sdiff.mp hi).1)),
    div_mul_eq_mul_div,le_div_iff₀ hp,sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht hh.le)
  rw [sum_mul]
  refine le_trans (b := ∑ i ∈ range (I n) \ window n (J n),
    weightAt (coord n i)^p*V n i*core n^p) (sum_le_sum fun i hi => ?_)
      (sum_le_sum_of_subset_of_nonneg sdiff_subset fun i hi _ => mul_nonneg (h₁ i hi) hh.le)
  obtain ⟨hx,hy⟩ := mem_sdiff.mp hi
  have hu := pow_le_pow_left₀ margin_pos.le (he _ (hJ n) _ hy) p
  rw [mul_pow] at hu
  refine (mul_le_mul_of_nonneg_left hu (hn _ (mem_range.mp hx))).trans_eq ?_
  rw [coord]
  ring

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
