/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Discrete transfer tensors and finite memory

A discrete dynamical map is reconstructed by convolving its transfer tensors with its
earlier values. Lag index zero denotes the immediately preceding step. This is the
discrete reconstruction and recurrence of [TransTensor14], Eqs. (2)–(3). The norm estimates use a normed
ring, for example bounded endomorphisms with composition and the operator norm.

The error bounds concern omission of discrete lags. They assume a bound on the
exact trajectory and do not identify the discrete coefficients with a continuous
memory kernel sampled at a finite step size.
-/

@[expose] public section

namespace Qatlib.Concepts.MemoryKernel.TransferTensorSim

open scoped BigOperators

variable {A : Type*}

/-- At step `n + 1`, sum the lagged products over the available history. -/
def convolution [Semiring A] (kernel history : ℕ → A) (n : ℕ) : A :=
  ∑ j : Fin (n + 1), kernel j * history (n - j)

/-- Reconstruct the tensor for delay `n + 1` from the dynamical map at that time and earlier lags. -/
def transferTensor [Ring A] (maps : ℕ → A) (n : ℕ) : A :=
  match n with
  | 0 => maps 1
  | n + 1 => maps (n + 2) -
      ∑ j : Fin (n + 1), transferTensor maps j * maps (n + 1 - j)
termination_by n
decreasing_by
  have := j.isLt
  omega

/-- One convolution step reproduces the dynamical map when its initial value is the identity. -/
theorem convolution_transferTensor [Ring A] (maps : ℕ → A) (initial : maps 0 = 1)
    (n : ℕ) : convolution (transferTensor maps) maps n = maps (n + 1) := by
  cases n with
  | zero => simp [convolution, transferTensor, initial]
  | succ n =>
    rw [convolution, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, initial, mul_one]
    rw [transferTensor.eq_2]
    abel

/-- Keep precisely the first `order` lags, counting the immediate predecessor as the first. -/
def truncate [Zero A] (kernel : ℕ → A) (order lag : ℕ) : A :=
  if lag < order then kernel lag else 0

/-- The truncated convolution uses full history until the first omitted lag becomes available. -/
theorem convolution_truncate_of_lt [Semiring A] (kernel history : ℕ → A)
    {order n : ℕ} (h : n < order) :
    convolution (truncate kernel order) history n = convolution kernel history n := by
  apply Finset.sum_congr rfl
  intro j _
  have := j.isLt
  simp [truncate, show (j : ℕ) < order by omega]

/-- A trajectory with a specified initial value and a stationary discrete memory kernel. -/
def IsTrajectory [Semiring A] (kernel : ℕ → A) (initial : A) (history : ℕ → A) : Prop :=
  history 0 = initial ∧ ∀ n, history (n + 1) = convolution kernel history n

/-- Propagate a state by the discrete convolution from a prescribed initial state. -/
def propagate [Semiring A] (kernel : ℕ → A) (initial : A) (t : ℕ) : A :=
  match t with
  | 0 => initial
  | n + 1 => ∑ j : Fin (n + 1), kernel j * propagate kernel initial (n - j)
termination_by t
decreasing_by omega

/-- The recursive propagator satisfies the initial condition and the convolution equation. -/
theorem propagate_isTrajectory [Semiring A] (kernel : ℕ → A) (initial : A) :
    IsTrajectory kernel initial (propagate kernel initial) :=
  ⟨propagate.eq_1 _ _, fun n => propagate.eq_2 _ _ n⟩

/-- Finite-memory propagation agrees with full propagation through time `order`, inclusive. -/
theorem trajectory_eq_through_order [Semiring A] {kernel exact approx : ℕ → A}
    {initial : A} {order : ℕ} (full : IsTrajectory kernel initial exact)
    (cut : IsTrajectory (truncate kernel order) initial approx)
    {n : ℕ} (hn : n ≤ order) : approx n = exact n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact cut.1.trans full.1.symm
    | succ n =>
      rw [cut.2, full.2, convolution_truncate_of_lt _ _ (by omega)]
      apply Finset.sum_congr rfl
      intro j _
      rw [ih (n - j) (by omega) (by omega)]

/-- The available omitted lags' total operator norm. -/
noncomputable def tailMass [NormedRing A] (kernel : ℕ → A) (order n : ℕ) : ℝ :=
  ∑ j : Fin (n + 1), if order ≤ (j : ℕ) then ‖kernel j‖ else 0

/-- The available retained lags' total operator norm. -/
noncomputable def retainedMass [NormedRing A] (kernel : ℕ → A) (order n : ℕ) : ℝ :=
  ∑ j : Fin (n + 1), ‖truncate kernel order j‖

/-- A single step propagates earlier errors through the retained lags and adds the omitted tail. -/
theorem norm_convolution_sub_truncated_le [NormedRing A] (kernel exact approx : ℕ → A)
    (order n : ℕ) {B E : ℝ}
    (hB : ∀ t ≤ n, ‖exact t‖ ≤ B) (hE : ∀ t ≤ n, ‖exact t - approx t‖ ≤ E) :
    ‖convolution kernel exact n - convolution (truncate kernel order) approx n‖ ≤
      retainedMass kernel order n * E + tailMass kernel order n * B := by
  rw [convolution, convolution, ← Finset.sum_sub_distrib, retainedMass, tailMass,
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hj : n - (j : ℕ) ≤ n := Nat.sub_le n j
  by_cases kept : (j : ℕ) < order
  · simp only [truncate, kept, Nat.not_le_of_lt kept, ite_true, ite_false, zero_mul, add_zero,
      ← mul_sub]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hE _ hj) (norm_nonneg _))
  · simp only [truncate, kept, Nat.le_of_not_gt kept, ite_false, ite_true, zero_mul, sub_zero,
      norm_zero, zero_add]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hB _ hj) (norm_nonneg _))

/-- The accumulated amplification of a unit per-step defect under a retained mass bound `q`. -/
def amplification (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => q * amplification q n + 1

/-- For nonnegative mass, the cumulative amplification grows with the number of steps. -/
theorem amplification_monotone {q : ℝ} (hq : 0 ≤ q) : Monotone (amplification q) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => simp [amplification]
  | succ n =>
    simpa only [amplification] using
      add_le_add (mul_le_mul_of_nonneg_left ‹_› hq) (le_refl (1 : ℝ))

/-- Uniform bounds on retained mass and the tail yield a geometric cumulative norm estimate. -/
theorem norm_trajectory_sub_truncated_le [NormedRing A] {kernel exact approx : ℕ → A}
    {initial : A} {order : ℕ} {B q δ : ℝ}
    (full : IsTrajectory kernel initial exact)
    (cut : IsTrajectory (truncate kernel order) initial approx)
    (hB : 0 ≤ B) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (bounded : ∀ t, ‖exact t‖ ≤ B)
    (retained : ∀ t, retainedMass kernel order t ≤ q)
    (tail : ∀ t, tailMass kernel order t ≤ δ) (n : ℕ) :
    ‖exact n - approx n‖ ≤ (δ * B) * amplification q n := by
  have nonneg (t : ℕ) : 0 ≤ amplification q t :=
    (amplification_monotone hq) (Nat.zero_le t)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [full.1, cut.1, amplification]
    | succ n =>
      rw [full.2, cut.2, amplification]
      let E := δ * B * amplification q n
      have hE : 0 ≤ E := mul_nonneg (mul_nonneg hδ hB) (nonneg n)
      calc
        _ ≤ retainedMass kernel order n * E + tailMass kernel order n * B :=
          norm_convolution_sub_truncated_le kernel exact approx order n
            (fun t _ => bounded t) (fun t ht =>
              (ih t (by omega)).trans (mul_le_mul_of_nonneg_left
                (amplification_monotone hq ht) (mul_nonneg hδ hB)))
        _ ≤ q * E + δ * B := add_le_add
          (mul_le_mul_of_nonneg_right (retained n) hE)
          (mul_le_mul_of_nonneg_right (tail n) hB)
        _ = _ := by dsimp [E]; ring

/-- Contractive retained mass gives a horizon-independent amplification bound. -/
theorem amplification_le_inverse {q : ℝ} (hq : 0 ≤ q) (contractive : q < 1) (n : ℕ) :
    amplification q n ≤ (1 - q)⁻¹ := by
  have pos : 0 < 1 - q := sub_pos.mpr contractive
  induction n with
  | zero => exact inv_nonneg.mpr pos.le
  | succ n ih =>
    rw [amplification]
    calc
      _ ≤ q * (1 - q)⁻¹ + 1 := add_le_add (mul_le_mul_of_nonneg_left ih hq) le_rfl
      _ = _ := by field_simp [pos.ne']; ring

/-- Nonexpansive retained mass gives a bound linear in the number of steps. -/
theorem amplification_le_steps {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) :
    amplification q n ≤ (n : ℝ) := by
  induction n with
  | zero => simp [amplification]
  | succ n ih =>
    rw [amplification, Nat.cast_succ]
    exact add_le_add
      ((mul_le_mul_of_nonneg_left ih hq).trans
        (mul_le_of_le_one_left (Nat.cast_nonneg n) hq')) le_rfl

end Qatlib.Concepts.MemoryKernel.TransferTensorSim
