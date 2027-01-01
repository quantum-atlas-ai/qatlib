/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.MeanRule.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Three pairwise intersecting labels versus a hypergraph triangle

The literal no-triple condition of the cited Definition 2.1 excludes
a star with three labels through one common site. For this reading
the mean-centered rule enjoys a uniform exponential root-degree bound.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Arity

open PredicateFour.CSPFamily Dependence MeanRule

variable {V : Type} [DecidableEq V] {m : ℕ}

/-- The additional no-triple clause of the cited definition, in the
form used by the library's source model of the cited paper. -/
def NoTriple (R : Fin m → Finset V) := ¬ ∃ i j l, i ≠ j ∧ j ≠ l ∧ i ≠ l ∧
  (R i ∩ R j).Nonempty ∧ (R j ∩ R l).Nonempty ∧ (R i ∩ R l).Nonempty

/-- Pairwise intersection alone would already give the forbidden
triple, even when all three intersections use a single common site. -/
theorem degree_two {R : Fin m → Finset V} (ht : NoTriple R) (v : V) :
    (atVertex R v).card ≤ 2 := by
  by_contra! h
  obtain ⟨i,j,l,hi,hj,hl,hij,hil,hjl⟩ := Finset.two_lt_card_iff.mp h
  simp only [atVertex,Finset.mem_filter] at hi hj hl
  exact ht ⟨i,j,l,hij,hjl,hil,⟨v,Finset.mem_inter.mpr ⟨hi.2,hj.2⟩⟩,
    ⟨v,Finset.mem_inter.mpr ⟨hj.2,hl.2⟩⟩,⟨v,Finset.mem_inter.mpr ⟨hi.2,hl.2⟩⟩⟩

variable [Fintype V] {P : Type} [Fintype P] [DecidableEq P] {k D : ℕ}
variable (F : CSPFamily V P) (b : V → Bool)
variable (ht : F.Typical)
variable (hb : ∀ i p x, (F.pred i p).val x = 0 ∨ (F.pred i p).val x = 1)
variable (hw : F.BoundedArity k) (h₂ : ∀ i, 2 ≤ (F.scope i).card)
variable (htop : ∀ i p, Walsh.coeff (F.pred i p).val (F.scope i) ≠ 0)
variable (hi : Function.Injective F.scope) (hn : NoTriple F.scope)
include ht hb hw h₂ htop hi hn

/-- Under the literal no-triple reading, every site contributes at
least an exponential coefficient times its root degree. -/
theorem literal_site (j : V) :
    1/(8*(8:ℝ)^k)*Real.sqrt (atVertex F.scope j).card ≤ gain F j b := by
  have hd := degree_two hn j
  rcases (atVertex F.scope j).eq_empty_or_nonempty with he|he
  · rw [he,Finset.card_empty,Nat.cast_zero,Real.sqrt_zero,mul_zero]
    exact nonnegative F j b ht hb
  have hs : Real.sqrt (atVertex F.scope j).card ≤ 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num,(show ((atVertex F.scope j).card:ℝ) ≤ 2 by exact_mod_cast hd).trans
      (by norm_num)⟩
  refine le_trans (mul_le_mul_of_nonneg_left hs (by positivity)) ?_
  refine le_trans ?_ (local_gain F j b hb hw h₂ htop ht hi he)
  have h := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.add_le_add_left hd k))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h
    (by positivity : (0:ℝ) ≤ 1/4^k))
  rw [pow_add,show (8:ℝ)^k = 4^k*2^k by rw [← mul_pow]; norm_num]
  ring

/-- First root-degree inequality (6.19) at every k on the narrow scope. -/
theorem literal_sum :
    1/(8*(8:ℝ)^k) * (∑ j, Real.sqrt (atVertex F.scope j).card) ≤ Centered.average F b := by
  rw [total F b ht,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => literal_site F b ht hb hw h₂ htop hi hn j

/-- The corresponding average satisfaction fraction. -/
theorem literal (hd : F.BoundedDegree D) (hD : 0 < D) :
    F.muFamily + 1/(8*(8:ℝ)^k)/Real.sqrt D ≤ observed F b := by
  apply transfer
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (Greedy.root_count F.scope
    (fun i => Finset.card_pos.mp (by have := h₂ i; omega)) hd hD)
      (by positivity)).trans (literal_sum F b ht hb hw h₂ htop hi hn)

end Qatlib.Papers.QAOACSP16.MainResults.Arity
