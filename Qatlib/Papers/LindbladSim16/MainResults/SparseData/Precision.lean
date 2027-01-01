/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseData.Input
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Logarithmic precision schedule for fixed total diamond tolerance
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SparseData

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists (Slots)
open Qatlib.Papers.LindbladSim16.MainResults.SlotTerms (count overhead)
open Qatlib.Papers.LindbladSim16.MainResults.Euler (Spec)
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Lists)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm

variable {D d n m b a l : ℕ} {S t ε τ : ℝ}

/-- Relative operator error furnished by the entrywise precision. -/
def loss (D l : ℕ) : ℝ := (D:ℝ)^2*(2/2^l)

theorem loss_nonneg (D l : ℕ) : 0 ≤ loss D l := by unfold loss; positivity

/-- Five guard bits, two address widths, and separate logarithmic
allowances for the number of jumps and scaled time over tolerance. -/
def precision (n m : ℕ) (τ ε : ℝ) :=
  2*n+5+Nat.clog 2 (m+1)+Nat.clog 2 (⌈τ/ε⌉₊+1)

theorem dimension (v : Fin D ≃ Reg n) : D = 2^n := by
  simpa only [Reg,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using
    Fintype.card_congr v

private theorem capacity (v : Fin D ≃ Reg n) (m : ℕ) (τ ε : ℝ) :
    D^2*32*(m+1)*(⌈τ/ε⌉₊+1) ≤ 2^precision n m τ ε := by
  rw [precision,dimension v,pow_add,pow_add,pow_add,mul_comm 2 n,pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_pow_clog one_lt_two _))
    (Nat.le_pow_clog one_lt_two _)

theorem available (v : Fin D ≃ Reg n) (m : ℕ) (τ ε : ℝ) :
    16*((m:ℝ)+1)*loss D (precision n m τ ε)*((⌈τ/ε⌉₊:ℝ)+1) ≤ 1 := by
  have he : (D:ℝ)^2*32*(m+1)*((⌈τ/ε⌉₊:ℝ)+1) ≤ 2^precision n m τ ε := by
    exact_mod_cast capacity v m τ ε
  unfold loss
  field_simp
  linarith only [he]

theorem small (v : Fin D ≃ Reg n) (m : ℕ) (τ ε : ℝ) :
    loss D (precision n m τ ε) ≤ 1 := by
  have ht : 1 ≤ 16*((m:ℝ)+1)*((⌈τ/ε⌉₊:ℝ)+1) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (by simp)) (by simp)
  have hu := mul_le_mul_of_nonneg_right ht (loss_nonneg D (precision n m τ ε))
  linarith only [hu,available v m τ ε]

/-- The dyadic approximation spends at most half the total budget. -/
theorem allocation (v : Fin D ≃ Reg n) (m : ℕ) (τ : ℝ) (he : 0 < ε) :
    τ*(8*((m:ℝ)+1)*loss D (precision n m τ ε)) ≤ ε/2 := by
  have hx : τ ≤ ((⌈τ/ε⌉₊:ℝ)+1)*ε := by
    rw [←div_le_iff₀ he]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  have hp := mul_le_mul_of_nonneg_right hx
    (show 0 ≤ 8*((m:ℝ)+1)*loss D (precision n m τ ε) from
      mul_nonneg (by positivity) (loss_nonneg _ _))
  linarith only [hp,mul_le_mul_of_nonneg_right (available v m τ ε) he.le]

end Qatlib.Papers.LindbladSim16.MainResults.SparseData
