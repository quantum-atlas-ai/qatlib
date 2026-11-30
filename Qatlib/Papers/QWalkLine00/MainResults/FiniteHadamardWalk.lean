/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Finite position-space Hadamard walk

The walk in [NayakVishwanath2000], arXiv:quant-ph/0010117v1, first applies the
Hadamard coin and then shifts left or right. Integer amplitudes omit the
common factor `2^(-t/2)`. Squared amplitudes are summed over the two coin
values before taking position probabilities.
-/

namespace Qatlib.Papers.QWalkLine00

/-- One unnormalized Hadamard step followed by the moving shift. -/
def hadamardStep (ψ : ℤ → ℤ × ℤ) (x : ℤ) : ℤ × ℤ :=
  ((ψ (x + 1)).1 + (ψ (x + 1)).2, (ψ (x - 1)).1 - (ψ (x - 1)).2)

/-- The unnormalized position-space amplitudes after a finite number of steps. -/
def walkAmplitude (coin : ℤ × ℤ) : ℕ → ℤ → ℤ × ℤ
  | 0, x => if x = 0 then coin else (0, 0)
  | t + 1, x => hadamardStep (walkAmplitude coin t) x

/-- At time `t`, only the positions −t, −t+2, …, t can be occupied. -/
theorem walk_amplitude_support (coin : ℤ × ℤ) (t : ℕ) (x : ℤ)
    (h : x < -(t : ℤ) ∨ (t : ℤ) < x ∨ (x + t) % 2 ≠ 0) :
    walkAmplitude coin t x = (0, 0) := by
  induction t generalizing x with
  | zero =>
      have hx : x ≠ 0 := by omega
      simp [walkAmplitude, hx]
  | succ t ih =>
      have hl : walkAmplitude coin t (x + 1) = (0, 0) := ih _ (by omega)
      have hr : walkAmplitude coin t (x - 1) = (0, 0) := ih _ (by omega)
      simp [walkAmplitude, hadamardStep, hl, hr]

/-- Reflection exchanges the left and right initial coins with a time-dependent
sign and a quarter turn in coin space. -/
theorem reflected_initial_coin (t : ℕ) (x : ℤ) :
    walkAmplitude (0, 1) t x =
      (-((-1 : ℤ) ^ t) * (walkAmplitude (1, 0) t (-x)).2,
        (-1 : ℤ) ^ t * (walkAmplitude (1, 0) t (-x)).1) := by
  induction t generalizing x with
  | zero =>
      by_cases hx : x = 0 <;> simp [walkAmplitude, hx]
  | succ t ih =>
      have hl : -(x + 1) = -x - 1 := by ring
      have hr : -(x - 1) = -x + 1 := by ring
      simp only [walkAmplitude, hadamardStep, ih, hl, hr, pow_succ]
      congr 1 <;> ring

/-- Interference vanishes when the left and right initial amplitudes have a
relative phase of `i`. The summed squared numerators are reflection symmetric. -/
theorem symmetric_coin_position_weight (t : ℕ) (x : ℤ) :
    let weight := fun y : ℤ =>
      let l := walkAmplitude (1, 0) t y
      let r := walkAmplitude (0, 1) t y
      l.1 ^ 2 + l.2 ^ 2 + r.1 ^ 2 + r.2 ^ 2
    weight x = weight (-x) := by
  dsimp only
  rw [reflected_initial_coin t x, reflected_initial_coin t (-x), neg_neg]
  have h : ((-1 : ℤ) ^ t) ^ 2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have hn : (-((-1 : ℤ) ^ t)) ^ 2 = 1 := by
    calc _ = ((-1 : ℤ) ^ t) ^ 2 := by ring
      _ = 1 := h
  simp only [mul_pow, hn, h, one_mul]
  ring

/-- The leftmost position has only the all-left path, with amplitude 1 in
the left coin after removing the common Hadamard normalization. -/
theorem leftmost_amplitude (t : ℕ) :
    walkAmplitude (1, 0) t (-(t : ℤ)) = (1, 0) := by
  induction t with
  | zero => simp [walkAmplitude]
  | succ t ih =>
      have hpos : -(↑(t + 1) : ℤ) + 1 = -(t : ℤ) := by omega
      have hzero := walk_amplitude_support (1, 0) t (-(↑(t + 1) : ℤ) - 1)
        (Or.inl (by omega))
      change hadamardStep (walkAmplitude (1, 0) t) (-(↑(t + 1) : ℤ)) = _
      rw [hadamardStep, hpos, ih, hzero]
      norm_num

/-- The first right step has amplitude 1, and the all-right path thereafter
alternates in sign. In particular the one-sided endpoint survives beyond any
strictly smaller linear window. -/
theorem rightmost_amplitude (t : ℕ) :
    walkAmplitude (1, 0) (t + 1) ((t : ℤ) + 1) = (0, (-1 : ℤ) ^ t) := by
  induction t with
  | zero => norm_num [walkAmplitude, hadamardStep]
  | succ t ih =>
      have hpos : (↑(t + 1) : ℤ) + 1 - 1 = (t : ℤ) + 1 := by omega
      have hzero := walk_amplitude_support (1, 0) (t + 1) ((↑(t + 1) : ℤ) + 1 + 1)
        (Or.inr (Or.inl (by omega)))
      change hadamardStep (walkAmplitude (1, 0) (t + 1)) ((↑(t + 1) : ℤ) + 1) = _
      rw [hadamardStep, hpos, ih, hzero]
      simp [pow_succ]

/-- The original left-coin walk is asymmetric at time 3, even though the
relative-phase initial coin has symmetric position probabilities. -/
theorem left_coin_three_step_asymmetry :
    walkAmplitude (1, 0) 3 (-1) = (2, 1) ∧
    walkAmplitude (1, 0) 3 1 = (-1, 0) := by
  decide +kernel

private def nextRow : List (ℤ × ℤ) → (ℤ × ℤ) → List (ℤ × ℤ)
  | [], b => [(0, b.1 - b.2)]
  | a :: as, b => (a.1 + a.2, b.1 - b.2) :: nextRow as a

private def walkRow : ℕ → List (ℤ × ℤ)
  | 0 => [(1, 0)]
  | t + 1 => nextRow (walkRow t) (0, 0)

/-- Reading a single column of the next parity row implements the two shifted
coin components. The prior row is extended by zero. -/
private theorem next_row_get (row : List (ℤ × ℤ)) (prev : ℤ × ℤ) (j : ℕ) :
    (nextRow row prev)[j]?.getD (0, 0) =
      let a := row[j]?.getD (0, 0)
      let b := match j with
        | 0 => prev
        | k + 1 => row[k]?.getD (0, 0)
      (a.1 + a.2, b.1 - b.2) := by
  induction row generalizing prev j with
  | nil => cases j <;> simp [nextRow]
  | cons a row ih =>
      cases j with
      | zero => rfl
      | succ j => cases j <;> simpa [nextRow] using ih a _

/-- Column `j` of the parity row represents position `2*j-t`. -/
private theorem walk_row_get (t j : ℕ) :
    (walkRow t)[j]?.getD (0, 0) = walkAmplitude (1, 0) t (2 * (j : ℤ) - t) := by
  induction t generalizing j with
  | zero =>
      cases j with
      | zero => rfl
      | succ j =>
          simp [walkRow, walkAmplitude, show (j : ℤ) + 1 ≠ 0 by omega]
  | succ t ih =>
      have hleft : 2 * (j : ℤ) - (↑(t + 1) : ℤ) + 1 = 2 * (j : ℤ) - t := by omega
      change (nextRow (walkRow t) (0, 0))[j]?.getD (0, 0) =
        hadamardStep (walkAmplitude (1, 0) t) (2 * (j : ℤ) - (↑(t + 1) : ℤ))
      rw [next_row_get, hadamardStep, hleft, ih]
      cases j with
      | zero =>
          have hz : walkAmplitude (1, 0) t (2 * (↑(0 : ℕ) : ℤ) - ↑(t + 1) - 1) = (0, 0) :=
            walk_amplitude_support (1, 0) t _ (Or.inl (by omega))
          rw [hz]
      | succ j =>
          have hr : 2 * (↑(j + 1) : ℤ) - ↑(t + 1) - 1 = 2 * (j : ℤ) - t := by omega
          rw [hr, ← ih j]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The exact position probability at the interior point −30 after 64 steps.
The squared comparison certifies that the probability exceeds 1/(64√2). -/
theorem left_coin_step64_interior_height :
    let v := walkAmplitude (1, 0) 64 (-30)
    let p : ℚ := ((v.1 ^ 2 + v.2 ^ 2 : ℤ) : ℚ) / 2 ^ 64
    p = 345694823970426649 / 9223372036854775808 ∧ 1 < 2 * (64 * p) ^ 2 := by
  have h := (walk_row_get 64 17).symm
  change walkAmplitude (1, 0) 64 (-30) = _ at h
  dsimp only
  rw [h]
  decide +kernel

end Qatlib.Papers.QWalkLine00
