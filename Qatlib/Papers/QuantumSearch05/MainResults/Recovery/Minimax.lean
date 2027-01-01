/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Decision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Minimax search with one query and a finite label population

The reference is [Grover2005], [arXiv:quant-ph/0503205v1](https://arxiv.org/abs/quant-ph/0503205v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QuantumSearch05.MainResults.Recovery

open Finset
namespace ClassicalPick
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The hidden-label bound holds against any finite mixture of decision trees.
The second label can depend on the actual result of the first probe. -/
theorem randomized {R : Type} [Fintype R] (hn : 2 ≤ Fintype.card I)
    (U : Finset I) (p : R → ℝ) (hp : ∀ r, 0 ≤ p r) (hs : ∑ r, p r = 1)
    (d : R → Choice I) :
    ∃ σ : Equiv.Perm I, fresh U ≤ ∑ r, p r*risk U σ (d r) := by
  by_contra! h
  have ha := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun σ _ => h σ)
  rw [Finset.sum_const,card_univ,nsmul_eq_mul,Finset.sum_comm] at ha
  have hb := Finset.sum_le_sum (s := Finset.univ) fun r _ =>
    mul_le_mul_of_nonneg_left (lower hn U (d r)) (hp r)
  simp only [← sum_mul,hs,one_mul] at hb
  exact ha.not_ge (by simpa only [mul_sum] using hb)

/-- A uniform random relabeling of one fixed pair attains the lower
bound at every input relabeling, with no knowledge of the number of marks. -/
theorem optimal (hn : 2 ≤ Fintype.card I) (U : Finset I) {x y : I} (h : x ≠ y)
    (σ : Equiv.Perm I) :
    (∑ τ : Equiv.Perm I, risk U σ ⟨τ x,τ y,τ x⟩)/(Fintype.card (Equiv.Perm I):ℝ) =
      fresh U := by
  have he : (∑ τ : Equiv.Perm I, risk U σ ⟨τ x,τ y,τ x⟩) =
      ∑ τ : Equiv.Perm I, risk U τ ⟨x,y,x⟩ := by
    refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => ?_
    by_cases hx : σ (τ x) ∈ U <;> simp [risk,hx]
  rw [he,attainable hn U h,mul_comm, mul_div_cancel_right₀]
  exact_mod_cast (Fintype.card_pos (α := Equiv.Perm I)).ne'

/-- For any fixed fraction the benefit from excluding the queried label
is a finite-population correction with an explicit denominator. -/
theorem correction (hn : 2 ≤ Fintype.card I) (U : Finset I) :
    independent U - fresh U =
      ((U.card:ℝ)/Fintype.card I)*(1-U.card/(Fintype.card I:ℝ))/((Fintype.card I:ℝ)-1) := by
  have hh : (1:ℝ) < Fintype.card I := by exact_mod_cast (show 1 < Fintype.card I from hn)
  have hp := sub_pos.mpr hh
  have hx := zero_lt_one.trans hh
  rw [independent,all_misses,fresh_eq]
  field_simp
  ring

/-- At marked fraction seven eighths a single query followed by a distinct
fallback is perfect. Independent sampling has a nonzero failure rate. -/
theorem seven_of_eight :
    fresh ({0} : Finset (Fin 8)) = 0 ∧ independent ({0} : Finset (Fin 8)) = 1/64 ∧
      phaseShiftFailure (7/8) = 1/512 := by
  rw [fresh_eq,independent,all_misses]
  norm_num [phaseShiftFailure]

end ClassicalPick

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
