/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SymmetricBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Row sums in the forbidden interval

The two neighboring couplings of the transverse spin stay below
the kinetic diagonal throughout this interval. Eq. (18) converts
their deficit into an order-n³ margin, so the same trial energy
bounds all rows there for every interpolation parameter.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling

open Coherent Real
variable {n w q : ℕ} {s E : ℝ}

/-- Absolute coupling from layer w to w+1 along Eq. (20). -/
def hopping (n w : ℕ) (s : ℝ) :=
  (1-s)*(Nat.choose (n-1) 2:ℝ)*(1/2*edge n w)

/-- Diagonal entry of the corrected path. -/
def onsite (q n w : ℕ) (s : ℝ) :=
  (1-s)*(Nat.choose (n-1) 2:ℝ)*((n:ℝ)/2) + s*cost13 q n w

/-- A uniform contraction factor for a whole lattice layer. -/
def rate : ℝ := 80000/80001

/-- The rate is strictly positive and strictly below one. -/
theorem rate_bounds : 0 < rate ∧ rate < 1 := by norm_num [rate]

/-- Hopping has the expected sign along the physical path. -/
theorem hopping_nonneg (n w : ℕ) (hs : s ≤ 1) : 0 ≤ hopping n w s := by
  have hx := sub_nonneg.mpr hs
  unfold hopping edge
  positivity

private theorem field_bounds (hn : 10000 ≤ n) :
    (n:ℝ)^2/8 ≤ (Nat.choose (n-1) 2 : ℝ) ∧
      (Nat.choose (n-1) 2 : ℝ) ≤ (n:ℝ)^2 := by
  have hx : (10000:ℝ) ≤ n := by exact_mod_cast hn
  rw [Nat.cast_choose_two ℝ,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  constructor <;> nlinarith [sq_nonneg ((n:ℝ)-100)]

private theorem edges (hn : 10000 ≤ n) (hw : Interior n w 0) :
    edge n (w-1) ≤ 4999/10000*(n:ℝ) ∧ edge n w ≤ 4999/10000*(n:ℝ) := by
  unfold Interior at hw
  have hv : (10000:ℝ) ≤ n := by exact_mod_cast hn
  have hr : (40:ℝ)*w ≤ 19*n := by exact_mod_cast (show 40*w ≤ 19*n by omega)
  have hl : (w:ℝ) ≤ n := by linarith
  have hp : 0 ≤ (n:ℝ)-w := sub_nonneg.mpr hl
  have hx : (w:ℝ)*((n:ℝ)-w) ≤ 399/1600*(n:ℝ)^2 := by
    have hy : (n:ℝ)/40 ≤ (n:ℝ)/2-w := by linarith
    linarith [pow_le_pow_left₀ (by positivity) hy 2]
  have he : (n:ℝ) ≤ (n:ℝ)^2/10000 := by nlinarith
  unfold edge
  rw [Nat.cast_sub (by omega : 1 ≤ w),Nat.cast_one]
  constructor <;> apply sqrt_le_iff.mpr <;> refine ⟨by positivity,?_⟩ <;>
    linarith [sq_nonneg (n:ℝ),Nat.cast_nonneg (α := ℝ) w]

private theorem kinetic (hn : 10000 ≤ n) (hw : Interior n w 0) :
    (Nat.choose (n-1) 2:ℝ)*(1/2*edge n (w-1)+1/2*edge n w) + (n:ℝ)^3/80000 ≤
      (Nat.choose (n-1) 2:ℝ)*((n:ℝ)/2) := by
  have he := edges hn hw
  have hd : 1/2*edge n (w-1)+1/2*edge n w ≤ 4999/10000*(n:ℝ) := by linarith
  linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (Nat.choose (n-1) 2)),
    mul_le_mul_of_nonneg_right (field_bounds hn).1 (Nat.cast_nonneg n)]

/-- Summed adjacent couplings at any interpolation point. -/
theorem hopping_bound (hn : 10000 ≤ n) (hw : Interior n w 0)
    (hs : s ∈ Set.Icc (0:ℝ) 1) : hopping n (w-1) s + hopping n w s ≤ (n:ℝ)^3 := by
  have hp : 0 ≤ 1-s := sub_nonneg.mpr hs.2
  have hu : 1-s ≤ 1 := by linarith [hs.1]
  unfold hopping
  linarith only [mul_le_mul_of_nonneg_left (kinetic hn hw) hp,
    mul_le_mul_of_nonneg_right hu
      (by positivity : 0 ≤ (Nat.choose (n-1) 2:ℝ)*((n:ℝ)/2)),
    mul_nonneg hp (by positivity : 0 ≤ (n:ℝ)^3),
    mul_le_mul_of_nonneg_right (field_bounds hn).2 (Nat.cast_nonneg n),
    pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3]

/-- Trial comparison yields a uniform row contraction even at q = 3.
The hypothesis on E applies to the lowest eigenvalue by the Rayleigh
principle and the exact uniform-state mean. -/
theorem row_margin (hq : 3 ≤ q) (hn : 10000 ≤ n) (hw : Interior n w 0)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hE : E ≤ s*trial q n) :
    0 < onsite q n w s-E ∧
      hopping n (w-1) s + hopping n w s ≤ rate*(onsite q n w s-E) := by
  have h : hopping n (w-1) s + hopping n w s + (n:ℝ)^3/80000 ≤ onsite q n w s-E := by
    unfold hopping onsite
    linarith only [hE,mul_le_mul_of_nonneg_left (kinetic hn hw) (sub_nonneg.mpr hs.2),
      mul_le_mul_of_nonneg_left (diagonal_margin hq hn hw) hs.1]
  constructor
  · have hp : 0 < n := by omega
    exact lt_of_lt_of_le (add_pos_of_nonneg_of_pos
      (add_nonneg (hopping_nonneg _ _ hs.2) (hopping_nonneg _ _ hs.2)) (by positivity)) h
  · unfold rate
    linarith only [h,hopping_bound hn hw hs]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling
