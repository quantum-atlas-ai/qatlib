/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatRescale
public import Qatlib.Papers.AdiabVsAnn02.MainResults.WeightPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The same interpolation on all computational basis states

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Coherent Tunneling
open scoped Classical
variable {n m k j w a b : ℕ} {s t x y z r E C ε : ℝ}
variable {v u : Fin (n+1) → ℝ}

namespace Profiles

open Annealing WeightSector

/-- The problem on the whole Boolean cube, with the driver of Eq. (18). -/
def cube (n : ℕ) (s : ℝ) := full n (cost n) (Nat.choose (n-1) 2) s

/-- Hermiticity in the full basis. -/
theorem cube_self (n : ℕ) (s : ℝ) : (cube n s).IsHermitian :=
  WeightSector.hermitian _ _ _ _

/-- Ordered gap without a symmetry restriction. -/
def cube_split (n : ℕ) (s : ℝ) := lowTwoGapD (cube n s) (cube_self n s)

/-- Smallest gap anywhere on the original interpolation. -/
def cube_min (n : ℕ) := sInf (cube_split n '' Set.Icc (0:ℝ) 1)

/-- The nontrivial full space has at least two levels. -/
theorem enough (hn : 0 < n) : 2 ≤ Fintype.card (Bits n) := by
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  exact (show 2 ≤ n+1 by omega).trans Nat.lt_two_pow_self

/-- The field coefficient in front of an individual edge. -/
theorem coupling (hn : 3 ≤ n) (hs : s < 1) :
    0 < (1-s)*(Nat.choose (n-1) 2:ℝ)/2 :=
  div_pos (mul_pos (by linarith)
    (by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n-1))) (by norm_num)

/-- Away from the diagonal, only transverse bit flips contribute. -/
theorem cube_entry {a b : Bits n} (h : a ≠ b) : cube n s a b =
    -((1-s)*(Nat.choose (n-1) 2:ℝ)/2)*transverse n a b := by
  simp only [cube,full,driver,diagonalCost,Matrix.add_apply,Matrix.smul_apply,
    Matrix.sub_apply,one_apply_ne h,diagonal_apply_ne _ h,smul_eq_mul]
  ring

/-- All off-diagonal entries are nonpositive. -/
theorem cube_off (hn : 3 ≤ n) (hs : s < 1) : OffNonpos (cube n s) := by
  intro a b h
  rw [cube_entry h]
  apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (coupling hn hs).le)
  simp only [transverse,Matrix.of_apply]
  exact sum_nonneg (fun i _ => by split <;> norm_num)

/-- In particular the graph contains every cube edge. -/
theorem cube_edge (hn : 3 ≤ n) (hs : s < 1) (a : Bits n) (i : Fin n) :
    cube n s a (Annealing.flip i a) < 0 := by
  have ne : a ≠ Annealing.flip i a := by
    intro h
    have he := congrFun h i
    rw [flip_here] at he
    cases e : a i <;> simp [e] at he
  rw [cube_entry ne]
  apply mul_neg_of_neg_of_pos (neg_neg_of_pos (coupling hn hs))
  simp only [transverse,Matrix.of_apply]
  exact sum_pos' (fun _ _ => by split <;> norm_num) ⟨i,mem_univ _,by simp⟩

end Profiles

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
