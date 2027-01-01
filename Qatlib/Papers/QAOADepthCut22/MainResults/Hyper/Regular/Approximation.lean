/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular.LocalTree
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular.Variance
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.JointScore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Local tree approximation of the measured fraction

At each good root the expectation is exactly the fixed-degree
recurrence. At each exceptional root its discrepancy is at most
one. This argument requires just one good root to bound the
recurrence itself in the unit interval.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular

open Circuit Sampling
open scoped Classical

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
variable {H : E → Finset V} {r : E} {k D p : ℕ}

/-- Clause centers whose depth-p exploration has a collision. -/
def faults (H : E → Finset V) (p : ℕ) :=
  Finset.univ.filter fun e => ¬TreeAt H e p

/-- Absence of a collision yields the local tree hypotheses. -/
theorem not_fault {e : E} (he : e ∉ faults H p) : TreeAt H e p := by
  simpa [faults] using he

/-- The global girth assumption leaves no exceptional centers. -/
theorem no_faults (hu : uniform H k) (hg : largeGirth H p) : faults H p = ∅ :=
  Finset.eq_empty_of_forall_notMem fun e he => (Finset.mem_filter.mp he).2 (tree_of_girth hu hg e)

variable [Fintype V] (J : E → Bool) (β γ : Fin p → ℝ)

omit [DecidableEq E] in
private theorem mean_unit (H : E → Finset V) (D : ℕ) (e : E) :
    0 ≤ (∑ x, probability β γ (cost H J D) x * reward H J e x) ∧
      (∑ x, probability β γ (cost H J D) x * reward H J e x) ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun x _ =>
      mul_nonneg (probability_nonneg _ _ _ x) (reward_unit _ _ _ x).1
  · exact (Finset.sum_le_sum fun x _ =>
      mul_le_of_le_one_right (probability_nonneg _ _ _ x) (reward_unit _ _ _ x).2).trans_eq
        (probability_total _ _ _)

variable [NeZero k] (hu : uniform H k) (hd : regular H D) (hD : 0 < D)
include hu hd hD

/-- One local term already has the value in Eq. (8.4). -/
theorem tree_mean (ht : TreeAt H r p) :
    (∑ x, probability β γ (cost H J D) x * reward H J r x) =
      target k D (finiteValue k β γ D).re := by
  have hs : Real.sqrt ((D:ℝ) / (2 * ((k:ℝ)+1))) * scale k D = 1/2 := by
    rw [scale,← Real.sqrt_mul (by positivity),
      show (D:ℝ) / (2 * ((k:ℝ)+1)) * (((k:ℝ)+1) / (2 * (D:ℝ))) = (1/2:ℝ)^2 by field_simp,
      Real.sqrt_sq (by norm_num)]
  rw [target,← local_coefficient J β γ ht hu hd,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [mul_right_comm _ _ (scale k D),hs]
  simp only [reward,← mul_div_assoc,
    ← Finset.sum_div,mul_add,mul_one,Finset.sum_add_distrib,probability_total]
  ring

/-- The error is bounded by the exceptional fraction, regardless
of the incidence pattern on or around the exceptional clauses. -/
theorem fraction_error (hf : (faults H p).card < Fintype.card E) :
    |fraction H J D β γ - target k D (finiteValue k β γ D).re| ≤
      (↑(faults H p).card : ℝ) / Fintype.card E := by
  let y := target k D (finiteValue k β γ D).re
  let w := probability β γ (cost H J D)
  let F (e : E) := ∑ x, w x * reward H J e x
  have hn : 0 < (Fintype.card E : ℝ) := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt hf)
  have hs : ∃ e, e ∉ faults H p := by
    by_contra! h
    have h' : Finset.univ ⊆ faults H p := fun e _ => h e
    exact hf.not_ge (by simpa using Finset.card_le_card h')
  obtain ⟨e,he⟩ := hs
  have hy : 0 ≤ y ∧ y ≤ 1 := by
    unfold y
    rw [← tree_mean J β γ hu hd hD (not_fault he)]
    exact mean_unit J β γ H D e
  have hm : fraction H J D β γ - y = (∑ e, (F e - y)) / Fintype.card E := by
    have heq : fraction H J D β γ = (∑ e, F e) / Fintype.card E := by
      unfold fraction score
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      rfl
    rw [heq,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    field_simp
  rw [hm,abs_div,abs_of_pos hn]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hn.le
  rw [← Finset.univ_inter (faults H p),← Finset.filter_mem_eq_inter,← Finset.sum_boole]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases h : s ∈ faults H p
  · simp only [h,ite_true]
    obtain ⟨h₁,h₂⟩ : 0 ≤ F s ∧ F s ≤ 1 := mean_unit J β γ H D s
    exact abs_le.mpr ⟨by linarith [hy.2],by linarith [hy.1]⟩
  · have heq : F s = y := tree_mean J β γ hu hd hD (not_fault h)
    simp [h,heq]

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular
