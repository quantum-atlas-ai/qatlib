/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.LocalLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Independence of the exact product under subdivision
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]

/-- A uniform subdivision into arcs of length at most one half. -/
def slices (t : ℝ) := ⌈2*|t|⌉₊ + 1

/-- Criterion for a usable subdivision, expressed without division. -/
def Fits (t : ℝ) (n : ℕ) := 0 < n ∧ 2*|t| ≤ (n:ℝ)

/-- The canonical choice always gives a usable subdivision. -/
theorem slices_fit (t : ℝ) : Fits t (slices t) := by
  refine ⟨Nat.succ_pos _,?_⟩
  rw [slices,Nat.cast_add,Nat.cast_one]
  exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)

/-- The number of short arcs is linear in the absolute duration. -/
theorem slices_le (t : ℝ) : (slices t : ℝ) ≤ 2*(1+|t|) := by
  rw [slices,Nat.cast_add,Nat.cast_one]
  linarith [Nat.ceil_lt_add_one (show 0 ≤ 2*|t| by positivity)]

variable {Y : Operator D} {W : ℝ → Gate D} {s t : ℝ} {n m : ℕ}

/-- Any finer equal subdivision suffices as well. -/
theorem Fits.mono (h : Fits t n) (h' : n ≤ m) : Fits t m :=
  ⟨h.1.trans_le h',h.2.trans (Nat.cast_le.mpr h')⟩

/-- The signed substep is in the range of the local solution. -/
theorem Fits.small (h : Fits t n) : |t/n| ≤ 1/2 := by
  rw [abs_div,abs_of_nonneg (show 0 ≤ (n:ℝ) from Nat.cast_nonneg n)]
  exact (div_le_iff₀ (Nat.cast_pos.mpr h.1)).mpr (by linarith [h.2])

/-- Iterating the local group law is exact while the accumulated
time remains in the short interval. -/
theorem Short.steps (h : Short W Y) (hs : |s| ≤ 1/2) (hn : |(n:ℝ)*s| ≤ 1/2) :
    W ((n:ℝ)*s) = (W s)^n := by
  induction n with
  | zero => simp [h.1]
  | succ n ih =>
    have hp : |(n:ℝ)*s| ≤ 1/2 := by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hn
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ n)) (abs_nonneg s)).trans hn
    rw [Nat.cast_succ,add_mul,one_mul] at hn ⊢
    rw [h.add hp hs hn,ih hp,pow_succ]

/-- Refinement by a positive integer leaves the actual operator
unchanged, with no approximation or limiting procedure. -/
theorem Short.refine (h : Short W Y) (hn : Fits t n) (hm : 0 < m) :
    W (t/n)^n = W (t/(↑(m*n):ℝ))^(m*n) := by
  have hsmall := (hn.mono (show n ≤ m*n from Nat.le_mul_of_pos_left n hm)).small
  have he : (m:ℝ)*(t/(↑(m*n):ℝ)) = t/n := by
    rw [Nat.cast_mul]
    have h₁ : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have h₂ : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.1.ne'
    field_simp
  have hh := h.steps hsmall (show |(m:ℝ)*(t/(↑(m*n):ℝ))| ≤ 1/2 by rw [he];exact hn.small)
  rw [he] at hh
  rw [pow_mul,hh]

/-- The action at arbitrary signed time obtained by subdivision. -/
def joined (W : ℝ → Gate D) (t : ℝ) := W (t/slices t)^slices t

/-- All compatible subdivisions represent the same global action. -/
theorem Short.joined_eq (h : Short W Y) (hn : Fits t n) : joined W t = W (t/n)^n := by
  unfold joined
  rw [h.refine (slices_fit t) hn.1,h.refine hn (slices_fit t).1,Nat.mul_comm n (slices t)]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled
