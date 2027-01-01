/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Rival
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Control of quotient differences along a connecting path
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open StrongField (clip)

variable {X Y : Shape} {E : ℝ} {c : Fin 2}
variable {m : ℕ} {M : ℝ}

/-- Root jumps need only a uniform bound on the local component ratio. -/
theorem Rival.root_jump (h : Rival n s X Y) (a : Fin 2) (hi : i ≤ n)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (X a i*t*(quotient X Y a i-quotient X Y 1 i))^2 ≤
      N n^2*(2*bushLamGapAt n 1 s) := by
  have hp := h.nonneg
  fin_cases a
  case «1» =>
    change (X 1 i*t*(quotient X Y 1 i-quotient X Y 1 i))^2 ≤ _
    rw [sub_self,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    positivity
  change (X 0 i*t*(quotient X Y 0 i-quotient X Y 1 i))^2 ≤ _
  let j : Fin (n+1) := ⟨i,by omega⟩
  have he := h.edge (1,j) (0,j)
  rw [root_entry,sub_sq_comm] at he
  have ht' : drive s*strength n 1 = rootHop n s := by simp [rootHop,strength,N]
  rw [ht'] at he
  change rootHop n s*X 1 i*X 0 i*(quotient X Y 0 i-quotient X Y 1 i)^2 ≤ _ at he
  have hz : (X 0 i*t)^2 ≤ N n^2*(rootHop n s*X 1 i*X 0 i) := by
    apply (pow_le_pow_left₀ (mul_nonneg (h.band.pos 0 i).le ht.1)
      (mul_le_of_le_one_right (h.band.pos _ _).le ht.2) 2).trans
    have hh := le_mul_of_one_le_left (h.band.pos 1 i).le h.band.path.root
    have hh' := (h.band.root_step hi 0 1).trans (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
    linarith only [mul_le_mul_of_nonneg_right hh' (h.band.pos 0 i).le]
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_right hz (sq_nonneg _)).trans
  rw [mul_assoc (N n^2)]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

/-- An ordinary-layer edge controls the weighted jump with a single extra power of size. -/
theorem Rival.leaf_jump (h : Rival n s X Y) (hk : k < n) :
    (X 1 k*X 1 (k+1))*(quotient X Y 1 k-quotient X Y 1 (k+1))^2 ≤
      N n*(2*bushLamGapAt n 1 s) := by
  let l : Fin n := ⟨k,hk⟩
  have he := h.edge (1,l.castSucc) (1,l.succ)
  rw [leaf_entry] at he
  change drive s*Coherent.edge n k*X 1 k*X 1 (k+1)*
    (quotient X Y 1 k-quotient X Y 1 (k+1))^2 ≤ _ at he
  have hh := mul_nonneg (mul_nonneg (h.band.pos 1 k).le (h.band.pos 1 (k+1)).le)
    (sq_nonneg (quotient X Y 1 k-quotient X Y 1 (k+1)))
  linarith only [mul_le_mul_of_nonneg_left he (size_pos n).le,
    le_mul_of_one_le_left hh (h.band.path.leaf hk)]

/-- Change along the entire off chain segment connecting the two endpoint layers. -/
theorem Rival.segment (h : Rival n s X Y) (hc : Crossing n X m)
    (a b : Fin 2) (hij : i ≤ j) (hj : j ≤ n) :
    (X a i*X b j*(quotient X Y 1 i-quotient X Y 1 j))^2 ≤
      N n^(m+3)*(2*bushLamGapAt n 1 s) := by
  have hp := h.nonneg
  have hn := size_pos n
  let R := N n^m*(N n*(2*bushLamGapAt n 1 s))
  have hr : 0 ≤ R := by unfold R;positivity
  apply (ActionRate.telescope (quotient X Y 1) hr hij hj ?_).trans
  · apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg n)
      (show (n:ℝ) ≤ N n by unfold N;linarith only) 2) hr).trans
    unfold R
    rw [pow_add]
    exact le_of_eq (by ring)
  intro k hl ht
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_right (hc a b i j k hl ht hj) (sq_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.leaf_jump (ht.trans_le hj)) (by positivity)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
