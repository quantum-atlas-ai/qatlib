/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.ChainBound
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reflected half-step cosine modes of the flat path

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {n : ℕ}

namespace Cosine

open Real

/-- The allowed wave numbers, from zero up to but excluding π. -/
def theta (m : Fin n) : ℝ := m.val * π / n

/-- Candidate eigenvalues for the path Laplacian. -/
def rate (m : Fin n) : ℝ := 2-2*cos (theta m)

/-- The half-site displacement produces the reflecting boundary conditions. -/
def vector (m i : Fin n) : ℝ := cos (((i.val:ℝ)+1/2)*theta m)

/-- The central angle at a lattice site. -/
def angle (m i : Fin n) := ((i.val:ℝ)+1/2)*theta m

/-- The left ghost site equals the first actual coordinate. -/
theorem left (m i : Fin n) :
    reflExt (vector m) (i.val-1) = cos (angle m i - theta m) := by
  rw [reflExt_of_lt (by omega : i.val-1 < n),vector,angle]
  dsimp only
  rcases Nat.eq_zero_or_pos i.val with h|h
  · rw [h]
    push_cast
    rw [show ((0:ℝ)+1/2)*theta m-theta m = -((0+1/2)*theta m) by ring,cos_neg]
  · rw [Nat.cast_sub h,Nat.cast_one]
    congr 1
    ring

/-- The right ghost site agrees with the last coordinate because nθ is a multiple of π. -/
theorem right (m i : Fin n) :
    reflExt (vector m) (i.val+1) = cos (angle m i + theta m) := by
  by_cases hi : i.val+1 < n
  · rw [reflExt_of_lt hi,vector,angle]
    dsimp only
    push_cast
    congr 1
    ring
  have hn : 0 < n := by omega
  have hv : i.val = n-1 := by omega
  have ht : n * theta m = m.val * π := by
    rw [theta,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  rw [reflExt_of_le hn (by omega),vector,angle,hv]
  dsimp only
  rw [Nat.cast_sub hn,Nat.cast_one]
  have he : ((n:ℝ)-1+1/2)*theta m = m.val*π-theta m/2 := by rw [← ht]; ring
  rw [he,show (m.val:ℝ)*π-theta m/2+theta m = m.val*π+theta m/2 by ring,
    cos_sub,cos_add,sin_nat_mul_pi,zero_mul,add_zero,sub_zero]

/-- All n modes satisfy the exact eigenvalue equation, including both endpoints. -/
theorem solves (hn : 2 ≤ n) (m : Fin n) :
    IsEigenstate (SimpleGraph.pathGraph n) 0 (vector m) (rate m) := by
  funext i
  have he := deltaSq_pathGraph hn (vector m) i
  rw [deltaSq_eq_neg_lapMatrix,right,left,reflExt_of_lt i.isLt] at he
  have hi : vector m i = cos (angle m i) := rfl
  change -(_ : ℝ) = _ - 2 * vector m i + _ at he
  rw [hi,cos_add,cos_sub] at he
  rw [hamiltonian,add_mulVec,Pi.add_apply,mulVec_diagonal,Pi.zero_apply,zero_mul,
    add_zero,Pi.smul_apply,smul_eq_mul,rate,hi]
  linarith

/-- All wave numbers lie below π, so their half-angle has positive cosine. -/
theorem range_theta (m : Fin n) : 0 ≤ theta m ∧ theta m < π := by
  have hn : 0 < n := Nat.zero_lt_of_lt m.isLt
  rw [theta]
  refine ⟨by positivity,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_comm π]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast m.isLt) pi_pos

/-- Every cosine mode is nonzero. -/
theorem nonzero (m : Fin n) : vector m ≠ 0 := by
  have hn := Nat.zero_lt_of_lt m.isLt
  let z : Fin n := ⟨0,hn⟩
  have hz : 0 < vector m z := by
    rw [vector]
    dsimp only [z]
    rw [Nat.cast_zero]
    apply cos_pos_of_mem_Ioo
    have h := range_theta m
    constructor <;> linarith [pi_pos]
  intro he
  rw [he,Pi.zero_apply] at hz
  exact (lt_irrefl _ hz)

/-- Strict ordering rules out hidden multiplicity at the bottom. -/
theorem increasing (n : ℕ) : StrictMono (rate : Fin n → ℝ) := by
  intro m j h
  have hn := Nat.zero_lt_of_lt j.isLt
  have ht : theta m < theta j := by
    apply div_lt_div_of_pos_right _ (by positivity)
    exact mul_lt_mul_of_pos_right (by exact_mod_cast Fin.lt_def.mp h) pi_pos
  have hc := cos_lt_cos_of_nonneg_of_le_pi (range_theta m).1 (range_theta j).2.le ht
  rw [rate,rate]
  linarith

end Cosine

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
