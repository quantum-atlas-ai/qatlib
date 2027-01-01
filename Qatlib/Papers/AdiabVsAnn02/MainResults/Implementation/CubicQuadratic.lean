/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Variational and local energy inequalities for arbitrary real vectors

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Filter Coherent Tunneling Triple ActionRate
open Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking (position factor scale)
open scoped Topology ContDiff
variable {n m k i j q : ℕ} {s t a b c d x y z θ φ u v E C h ε δ κ : ℝ} {f g : ℕ → ℝ}

namespace TunnelingRate

open Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField (clip clip_dot extend_clip)
variable {J : Set ℝ} {L M R ζ E₀ E₁ : ℝ} {w χ : ℕ → ℝ}

/-- The chosen ground state gives the Rayleigh lower bound without
normalizing the trial vector. -/
theorem trial_bound (h : Mode q n s f) (w : ℕ → ℝ) :
    Prefactor.level q n s f*portion n w ≤ form q n s w := by
  have hg := mul_le_mul_of_nonneg_left (ground_lower (symH_isHermitian q n s) h.ground
    (clip n w)) (show 0 ≤ scale n by unfold scale; positivity)
  rw [Prefactor.level,Triple.E,mul_assoc,portion,
    ← Fin.sum_univ_eq_sum_range (fun i => w i^2) (n+1)]
  refine hg.trans_eq ?_
  rw [form,← Fin.sum_univ_eq_sum_range (fun i => w i*applyRow q n s w i) (n+1),
    mean,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [row_spin q s (Nat.le_of_lt_succ i.isLt)]
  exact mul_left_comm _ _ _

/-- Multiplication by the value of the reference recovers the row. -/
theorem value_mul (h : 0 < w i) :
    localValue q n s w i*w i = applyRow q n s w i := div_mul_cancel₀ _ h.ne'

/-- Rayleigh comparison for a test localized to rows with a given upper bound. -/
theorem test_upper (h : Mode q n s f) (hw : ∀ i, 0 < w i)
    (hc : ∀ i ≤ n, χ i ≠ 0 → localValue q n s w i ≤ E) :
    (Prefactor.level q n s f-E)*portion n (fun i => χ i*w i) ≤
      ∑ i ∈ range n, jump n s w χ i := by
  have ht := trial_bound h (fun i => χ i*w i)
  rw [localize] at ht
  have hm : (∑ i ∈ range (n+1), χ i^2*w i*applyRow q n s w i) ≤
      E*portion n (fun i => χ i*w i) := by
    rw [portion,mul_sum]
    apply sum_le_sum
    intro i hi
    by_cases he : χ i = 0
    · simp [he]
    rw [← value_mul (q := q) (s := s) (n := n) (hw i)]
    apply le_trans _ (mul_le_mul_of_nonneg_right (hc i (Nat.le_of_lt_succ (mem_range.mp hi)) he)
      (sq_nonneg (χ i*w i)))
    exact le_of_eq (by ring)
  rw [sub_mul]
  linarith only [ht,hm]

/-- All link contributions of a positive reference vector are nonnegative. -/
theorem jump_nonneg (hs : s ≤ 1) (hw : ∀ i, 0 < w i) (χ : ℕ → ℝ) (i : ℕ) :
    0 ≤ jump n s w χ i :=
  mul_nonneg (mul_nonneg (mul_nonneg (next_nonneg _ _ hs) (hw _).le) (hw _).le)
    (sq_nonneg _)

/-- A lower bound on the local values controls both the energy difference
and the weighted variation of the quotient on the retained interval. -/
theorem State.test_lower (hf : State q n s E f) (hw : ∀ i, 0 < w i)
    (hc : ∀ i ≤ n, χ i ≠ 0 → L ≤ localValue q n s w i) :
    (L-E)*portion n (fun i => χ i*f i)+
      (∑ i ∈ range n, jump n s w (fun j => χ j*f j/w j) i) ≤
        ∑ i ∈ range n, jump n s f χ i := by
  have ha := hf.localize χ
  rw [represent q s _ hw] at ha
  have hb : L*portion n (fun i => χ i*f i) ≤
      ∑ i ∈ range (n+1), localValue q n s w i*(χ i*f i)^2 := by
    rw [portion,mul_sum]
    apply sum_le_sum
    intro i hi
    by_cases he : χ i = 0
    · simp [he]
    exact mul_le_mul_of_nonneg_right (hc _ (Nat.le_of_lt_succ (mem_range.mp hi)) he)
      (sq_nonneg _)
  rw [sub_mul]
  linarith only [ha,hb]

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
