/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.DenseWork
public import Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution

@[expose] public section

/-!
# The global support and the exponent in Equation (36)

For positive n, m, C and tolerance ε, first bound the integer
lattice side length, then apply the exponential estimate to the
actual support budget. The resulting curve is quasi-polynomial in
the total number of steps for fixed local parameters and dimension.
It describes the size of the compiled program, exact moment data and
dense coefficient arrays. Sampling and replay are costed separately.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.GlobalCost

open LatticeEvolution DenseWork PauliWords

/-- A nonnegative coefficient for the integer side estimate. -/
def side (C ε : ℝ) : ℝ := 1 + 4 * C * (1 + max 0 (Real.log (2 * Real.sqrt 2 / ε)))

/-- Coefficient in the exponential, independent of the total step count. -/
def exponent (C ε : ℝ) (k d : ℕ) : ℝ := Real.log 64 * k * side C ε ^ d

/-- The resulting growth curve in L, omitting the constant prefactor. -/
def curve (a : ℝ) (d L : ℕ) : ℝ :=
  L * Real.exp (a * (1 + Real.log L) ^ d)

/-- The full integer ceiling for the global construction. -/
def sites (N k d n m : ℕ) (C ε : ℝ) :=
  min N (k * (2 * ⌊radius C n m ε⌋₊ + 1)^d)

/-- Count one full moment table, one dense coefficient sweep and a
budget for one execution of the known gate list per update. -/
def volume (L q : ℕ) := L * (4^q + Fintype.card (Slots (Word q)) + gateBudget q)

variable {C ε : ℝ} {n m N k d : ℕ}

theorem positive_side (hC : 0 < C) : 0 < side C ε := by
  have h : 0 ≤ max 0 (Real.log (2 * Real.sqrt 2 / ε)) := le_max_left _ _
  unfold side
  positivity

theorem nonneg (hC : 0 < C) : 0 ≤ exponent C ε k d := by
  have hs : 0 < side C ε := positive_side hC
  have hl : 0 < Real.log 64 := Real.log_pos (by norm_num)
  unfold exponent
  positivity

/-- The side length includes the center and both signs of each coordinate. -/
theorem integer_side (hC : 0 < C) (hε : 0 < ε) (hn : 0 < n) (hm : 0 < m) :
    (↑(2 * ⌊radius C n m ε⌋₊ + 1 : ℕ) : ℝ) ≤
      side C ε * (1 + Real.log (↑(n*m : ℕ))) := by
  let u := max 0 (Real.log (2 * Real.sqrt 2 / ε))
  let l := Real.log (↑(n*m : ℕ))
  have hl : 0 ≤ l := Real.log_nonneg (by exact_mod_cast (Nat.mul_pos hn hm))
  have hu : 0 ≤ u := le_max_left _ _
  have hv : radius C n m ε ≤ 2 * C * (u + l) := by
    apply max_le (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have he : 2 * Real.sqrt 2 * (n : ℝ) * m / ε =
        (2 * Real.sqrt 2 / ε) * (↑(n*m : ℕ)) := by push_cast; ring
    rw [he, Real.log_mul (by positivity) (by positivity)]
    exact add_le_add_left (le_max_right _ _) _
  have hf := (Nat.floor_le (show 0 ≤ radius C n m ε from le_max_left _ _)).trans hv
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  change _ ≤ (1 + 4 * C * (1 + u)) * (1 + l)
  linarith [show 0 ≤ C * u * l by positivity]

/-- Bound the actual support, retaining the cap at the register size. -/
theorem supports (N k d : ℕ) (hC : 0 < C) (hε : 0 < ε) (hn : 0 < n) (hm : 0 < m) :
    sites N k d n m C ε ≤ N ∧
    (↑(sites N k d n m C ε) : ℝ) ≤
      k * side C ε ^ d * (1 + Real.log (↑(n*m : ℕ))) ^ d := by
  refine ⟨min_le_left _ _,?_⟩
  have h := Nat.cast_le (α := ℝ) |>.mpr
    (show sites N k d n m C ε ≤ k * (2 * ⌊radius C n m ε⌋₊ + 1)^d from min_le_right _ _)
  refine h.trans ?_
  rw [Nat.cast_mul, Nat.cast_pow, mul_assoc (k : ℝ), ← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (integer_side hC hε hn hm) _) (Nat.cast_nonneg _)

/-- Convert any fixed multiple of the per-step exponential into the
same growth curve for the full trajectory. -/
theorem envelope (N k d r : ℕ) (hC : 0 < C) (hε : 0 < ε) (hn : 0 < n) (hm : 0 < m) :
    (↑((n*m) * (r * 64^sites N k d n m C ε) : ℕ) : ℝ) ≤
      r * curve (exponent C ε k d) d (n*m) := by
  let q := sites N k d n m C ε
  have hq : (64 : ℝ) ^ q ≤
      Real.exp (exponent C ε k d * (1 + Real.log (↑(n*m : ℕ))) ^ d) := by
    have hh := mul_le_mul_of_nonneg_left (supports N k d hC hε hn hm).2
      (Real.log_nonneg (show (1:ℝ) ≤ 64 by norm_num))
    rw [← Real.exp_log (by norm_num : (0:ℝ) < 64), ← Real.exp_nat_mul, Real.exp_le_exp]
    unfold exponent
    unfold q
    linarith only [hh]
  rw [Nat.cast_mul, Nat.cast_mul (m := r), Nat.cast_pow, Nat.cast_ofNat,
    curve, mul_left_comm (r : ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

/-- Explicit quasi-polynomial bound on the combined counts of Equation (36). -/
theorem global_bound (N k d : ℕ) (hC : 0 < C) (hε : 0 < ε) (hn : 0 < n) (hm : 0 < m) :
    (↑(volume (n*m) (sites N k d n m C ε)) : ℝ) ≤
      770 * curve (exponent C ε k d) d (n*m) := by
  let q := sites N k d n m C ε
  have h : volume (n*m) q ≤ (n*m) * (770 * 64^q) :=
    Nat.mul_le_mul_left _ (DenseWork.total q)
  refine (Nat.cast_le.mpr h).trans ?_
  simpa only [Nat.cast_ofNat] using envelope N k d 770 hC hε hn hm

end Qatlib.Papers.QImagTime19.MainResults.Resource.GlobalCost
