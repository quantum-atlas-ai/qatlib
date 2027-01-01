/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SpinFrequency.Address
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-!
# Pairwise coprime spacings on all spin addresses
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SpinFrequency

open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.GateBound (Table)

variable {n k d : ℕ}

/-- A common spacing divisible by every nonzero difference of
binary addresses. -/
def stride (n : ℕ) := 8*Nat.factorial (2^n)

/-- A positive diagonal term, affine in the individual address bits. -/
def interval (x : Reg n) := 1 + stride n*(index x+1)

theorem interval_lower (x : Reg n) : 8 ≤ interval x := by
  have hp := Nat.factorial_pos (2^n)
  have hs : 8 ≤ stride n := by unfold stride; omega
  have he : stride n ≤ stride n*(index x+1) := Nat.le_mul_of_pos_right _ (by omega)
  rw [interval]
  omega

private theorem forward (x y : Reg n) (h : index x < index y) :
    (interval x).Coprime (interval y) := by
  have hid : (index y-index x) ∣ stride n :=
    (Nat.dvd_factorial (by omega) ((Nat.sub_le _ _).trans (index_lt y).le)).trans
      (Nat.dvd_mul_left _ 8)
  have hc : (interval x).Coprime (stride n) := by simp [interval]
  have he : interval y = interval x + stride n*(index y-index x) := by
    rw [interval,interval,add_assoc,←Nat.mul_add]
    congr 2
    omega
  rw [he,Nat.coprime_self_add_right]
  exact hc.mul_right (hc.of_dvd_right hid)

theorem pairwise {x y : Reg n} (h : x ≠ y) : (interval x).Coprime (interval y) := by
  rcases lt_or_gt_of_ne ((index_injective _).ne h) with hl|hg
  · exact forward _ _ hl
  · exact (forward _ _ hg).symm

/-- Residues near a whole cycle or half a cycle represent the two
possible real signs of the final spin coherence. -/
def residue (b : Bool) (d : ℕ) := if b then 0 else d/2

/-- An integer depending on the entire input table. Its bit length
and the sizes of the induced Pauli coefficients are unrestricted. -/
theorem simultaneous (f : Table n) :
    ∃ k : ℕ, ∀ x : Reg n, k % interval x = residue (f x) (interval x) := by
  obtain ⟨k,hk⟩ := Nat.chineseRemainderOfFinset
    (fun x => residue (f x) (interval x)) interval Finset.univ
    (fun x _ => by have := interval_lower x; omega) (fun _ _ _ _ h => pairwise h)
  refine ⟨k,fun x => ?_⟩
  have he : residue (f x) (interval x) < interval x := by
    have := interval_lower x
    rw [residue]
    split <;> omega
  exact Eq.trans (hk x (Finset.mem_univ x)) (Nat.mod_eq_of_lt he)

end Qatlib.Papers.LindbladSim16.MainResults.SpinFrequency
