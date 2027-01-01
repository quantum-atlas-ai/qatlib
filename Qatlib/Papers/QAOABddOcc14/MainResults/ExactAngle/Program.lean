/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Template
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Integer operations before the endpoint comparison

Each coefficient of a projected test is obtained by a fixed arithmetic
program in the two input tables. The operation count and the exponent
bounding every intermediate integer are independent of the instance.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle

open Polynomial

/-- A fixed integer program. The numerical index counts both arithmetic
operations and reads of literals or input cells. -/
inductive Program : Parameters → ℕ → Prop where
  /-- One negative unit literal. -/
  | unit : Program (-1) 1
  /-- Read an input coefficient. -/
  | read (i : Cell) : Program (FreeCommRing.of i) 1
  /-- Perform one signed addition. -/
  | add {x y n m} : Program x n → Program y m → Program (x+y) (n+m+1)
  /-- Perform one signed multiplication. -/
  | mul {x y n m} : Program x n → Program y m → Program (x*y) (n+m+1)

/-- Compile each fixed integer parameter expression. -/
theorem compile (x : Parameters) : ∃ n, Program x n := by
  induction x using FreeCommRing.induction_on with
  | neg_one => exact ⟨_, .unit⟩
  | of i => exact ⟨_, .read i⟩
  | add _ _ hx hy =>
    obtain ⟨n,h⟩ := hx
    obtain ⟨m,g⟩ := hy
    exact ⟨_, .add h g⟩
  | mul _ _ hx hy =>
    obtain ⟨n,h⟩ := hx
    obtain ⟨m,g⟩ := hy
    exact ⟨_, .mul h g⟩

/-- Every subprogram has a corresponding height bound. -/
theorem Program.bound {x : Parameters} {n : ℕ} (h : Program x n)
    {a : Cell → ℤ} {B : ℤ} (hb : 2 ≤ B) (ha : ∀ i, |a i| ≤ B) :
    |FreeCommRing.lift a x| ≤ B^n := by
  have hb' : 1 ≤ B := by omega
  induction h with
  | unit => simp [hb']
  | read i => simpa using ha i
  | @add x y n m _ _ ix iy =>
    rw [map_add, pow_succ]
    have h₁ := pow_le_pow_right₀ hb' (Nat.le_add_right n m)
    have h₂ := pow_le_pow_right₀ hb' (Nat.le_add_left m n)
    apply (abs_add_le _ _).trans
    apply (add_le_add (ix.trans h₁) (iy.trans h₂)).trans
    rw [← mul_two]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  | @mul x y n m _ _ ix iy =>
    rw [map_mul, abs_mul]
    apply (mul_le_mul ix iy (abs_nonneg _) (by positivity)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ hb' (Nat.le_succ _)

/-- Basis-dependent constant bounding all readout coefficients linearly
in the number of equations. -/
def fee (D : ℕ) := rows D * max (price D slopeRow) (price D waveRow)

/-- The input of every fixed program is at most this linear size. -/
def budget (D m : ℕ) := 2 + m * fee D

theorem budget_two (D m : ℕ) : (2 : ℤ) ≤ budget D m := by
  unfold budget
  omega

/-- All possible coefficient reads, including the padded zeros, obey
the same instance-linear estimate. -/
theorem cell_bound {n D : ℕ} {A : E3Instance n} (hb : A.BoundedOccurrence D) (i : Cell) :
    |cells D A i| ≤ (budget D A.numEquations : ℤ) := by
  have h (f : ℤ → ℤ[X])
      (hf : price D f ≤ max (price D slopeRow) (price D waveRow)) :
      |(table D A f).coeff i.2| ≤ (budget D A.numEquations : ℤ) := by
    apply (table_coeff hb f i.2).trans
    unfold budget fee
    push_cast
    apply le_add_of_nonneg_of_le (by norm_num)
    gcongr
    exact_mod_cast hf
  unfold cells
  split
  · exact h slopeRow (le_max_left _ _)
  exact h waveRow (le_max_right _ _)

/-- Specialization preserves the degree cap and each coefficient is
computed by its fixed corresponding integer program. -/
theorem test_coeff (t : Test) (a : Cell → ℤ) (j : ℕ) :
    (instantiate a t).coeff j = FreeCommRing.lift a (t.coeff j) := by
  simp [instantiate]

/-- Each test has a degree and an integer operation cap depending only
on the test. -/
theorem test_size (t : Test) :
    ∃ N : ℕ, ∀ j ≤ t.natDegree, ∃ k ≤ N, Program (t.coeff j) k ∧
      ∀ {n D : ℕ} {A : E3Instance n}, A.BoundedOccurrence D →
        |(instantiate (cells D A) t).coeff j| ≤ (budget D A.numEquations : ℤ)^N := by
  choose k h using fun j => compile (t.coeff j)
  let N := (Finset.range (t.natDegree+1)).sup k
  refine ⟨N, fun j hj => ?_⟩
  have hk : k j ≤ N := Finset.le_sup (f := k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  refine ⟨k j,hk,h j,?_⟩
  intro n D A hb
  rw [test_coeff]
  exact ((h j).bound (budget_two _ _) (cell_bound hb)).trans
    (pow_le_pow_right₀ ((show (1 : ℤ) ≤ 2 by decide).trans (budget_two _ _)) hk)

end Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle
