/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Rotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Canonical magnetic ladder for integer and half-integer spin
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Spin


/-- Angular momentum J=N/2 has N+1 magnetic levels, numbered from
−J to J in unit steps. -/
abbrev SpinOp (N : ℕ) := Matrix (Fin (N+1)) (Fin (N+1)) ℂ

/-- Squared lowering amplitude at the level with index j. -/
def weight {N : ℕ} (j : Fin (N+1)) : ℝ := j.val*((N:ℝ)+1-j.val)

/-- The squared amplitude is nonnegative, including the lowest level. -/
theorem weight_nonneg {N : ℕ} (j : Fin (N+1)) : 0 ≤ weight j := by
  have hj : (j.val:ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  exact mul_nonneg (by positivity) (by linarith)

/-- Canonical spin lowering matrix on the magnetic basis. -/
def lowering (N : ℕ) : SpinOp N :=
  fun i j => if j.val = i.val+1 then (Real.sqrt (weight j) : ℂ) else 0

/-- The product of raising after lowering is the exact lower
transition diagonal. -/
theorem raise_lower (N : ℕ) :
    (lowering N)ᴴ * lowering N = diagonal (fun i => (weight i : ℂ)) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : 0 < i.val
  · let z : Fin (N+1) := ⟨i.val-1,by omega⟩
    have hz : i.val = z.val+1 := by unfold z; simp; omega
    rw [Finset.sum_eq_single z]
    · by_cases h : i = j
      · subst j
        rw [Matrix.conjTranspose_apply,lowering,ite_eq_left hz,← starRingEnd_apply,Complex.conj_ofReal,
          ← Complex.ofReal_mul,Real.mul_self_sqrt (weight_nonneg i),Matrix.diagonal_apply_eq]
      have hj : j.val ≠ z.val+1 := fun e => h (Fin.ext (hz.trans e.symm))
      simp [lowering,hj,Matrix.diagonal_apply_ne _ h]
    · intro x _ hx
      have h : i.val ≠ x.val+1 := fun e => hx (Fin.ext (by omega))
      simp [lowering,Matrix.conjTranspose_apply,h]
    · simp
  · have hz : i.val = 0 := by omega
    simp [Matrix.diagonal_apply,Matrix.conjTranspose_apply,lowering,weight,hz]

/-- The product in the opposite order has the reflected weights,
including the vanishing highest transition. -/
theorem lower_raise (N : ℕ) :
    lowering N * (lowering N)ᴴ =
      diagonal (fun i => ((i.val:ℂ)+1)*((N:ℂ)-i.val)) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i.val+1 < N+1
  · let z : Fin (N+1) := ⟨i.val+1,hi⟩
    have hz : z.val = i.val+1 := rfl
    rw [Finset.sum_eq_single z]
    · by_cases h : i = j
      · subst j
        simp only [Matrix.conjTranspose_apply,lowering,ite_eq_left hz,← starRingEnd_apply,Complex.conj_ofReal,
          ← Complex.ofReal_mul,Real.mul_self_sqrt (weight_nonneg z),Matrix.diagonal_apply_eq]
        unfold weight
        rw [hz]
        push_cast
        ring
      have hj : z.val ≠ j.val+1 := fun e => h (Fin.ext (by omega))
      simp [lowering,Matrix.conjTranspose_apply,hj,Matrix.diagonal_apply_ne _ h]
    · intro x _ hx
      have h : x.val ≠ i.val+1 := fun e => hx (Fin.ext e)
      simp [lowering,h]
    · simp
  · have hz : i.val = N := by omega
    have ho (x : Fin (N+1)) : x.val ≠ N+1 := by omega
    simp [Matrix.diagonal_apply,lowering,ho,hz]

/-- Linear norm bound in the dimension of the spin representation. -/
theorem lowering_norm (N : ℕ) : ‖lowering N‖ ≤ (N:ℝ)+1 := by
  have hs : ‖lowering N‖^2 ≤ ((N:ℝ)+1)^2 := by
    rw [sq,← CStarRing.norm_star_mul_self,Matrix.star_eq_conjTranspose,raise_lower,
      Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Complex.norm_real,Real.norm_of_nonneg (weight_nonneg i),weight,sq]
    have hi : (i.val:ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    exact mul_le_mul (by linarith) (by linarith [(Nat.cast_nonneg i.val : (0:ℝ) ≤ _)])
      (by linarith) (by positivity)
  nlinarith [norm_nonneg (lowering N),Nat.cast_nonneg (α := ℝ) N]

end Spin

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
