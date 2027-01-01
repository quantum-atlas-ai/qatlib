/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.PairPayoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact two-label average under a uniform relabeling

The reference is [Grover2005], [arXiv:quant-ph/0503205v1](https://arxiv.org/abs/quant-ph/0503205v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QuantumSearch05.MainResults.Recovery

open Finset
namespace ClassicalPick
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Sum over all relabelings before normalization. -/
def weight (U : Finset I) (x y : I) :=
  ∑ σ : Equiv.Perm I, miss U (σ x) (σ y)

omit [Fintype I] in
private theorem send {x y a b : I} (h : x ≠ y) (k : a ≠ b) :
    ∃ τ : Equiv.Perm I, τ x=a ∧ τ y=b := by
  let e := Equiv.swap x a
  have he : e x=a := Equiv.swap_apply_left _ _
  have hn : a ≠ e y := by
    intro hh
    exact h (e.injective (he.trans hh))
  refine ⟨e.trans (Equiv.swap (e y) b),?_,?_⟩
  · rw [Equiv.trans_apply,he,Equiv.swap_apply_of_ne_of_ne hn k]
  · exact Equiv.swap_apply_left _ _

/-- All ordered pairs of distinct labels have the same payoff sum. -/
theorem same (U : Finset I) {x y a b : I} (h : x ≠ y) (k : a ≠ b) :
    weight U x y = weight U a b := by
  obtain ⟨τ,hx,hy⟩ := send h k
  symm
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ ?_
  intro σ
  change miss U (σ a) (σ b) = miss U (σ (τ x)) (σ (τ y))
  rw [hx,hy]

private theorem one_sum (U : Finset I) (σ : Equiv.Perm I) :
    ∑ x, ∑ y, (if x=y then 0 else miss U (σ x) (σ y)) = (U.card:ℝ)*(U.card-1:ℝ) := by
  refine Eq.trans ?_ (distinct_misses U)
  refine Fintype.sum_equiv σ _ _ fun x => ?_
  refine Fintype.sum_equiv σ _ _ fun y => ?_
  simp only [σ.injective.eq_iff]

/-- Double counting all distinct pairs before averaging over relabelings. -/
theorem count (U : Finset I) {x y : I} (h : x ≠ y) :
    (Fintype.card I:ℝ)*((Fintype.card I:ℝ)-1)*weight U x y =
      Fintype.card (Equiv.Perm I)*(U.card:ℝ)*(U.card-1:ℝ) := by
  have he (a b : I) : (if a=b then (0:ℝ) else 1)*weight U x y =
      ∑ σ : Equiv.Perm I, if a=b then 0 else miss U (σ a) (σ b) := by
    by_cases k : a=b
    · simp [k]
    simpa only [ite_eq_right k,one_mul,weight] using same U h k
  have hc : (∑ a : I, ∑ b : I, if a=b then (0:ℝ) else 1) =
      (Fintype.card I:ℝ)*((Fintype.card I:ℝ)-1) := by
    simpa [miss] using distinct_misses (Finset.univ : Finset I)
  rw [← hc]
  simp only [sum_mul,he]
  have ha (a) :
      (∑ b, ∑ σ : Equiv.Perm I, if a=b then 0 else miss U (σ a) (σ b)) =
      ∑ σ : Equiv.Perm I, ∑ b, if a=b then 0 else miss U (σ a) (σ b) := sum_comm
  simp only [ha]
  rw [sum_comm]
  simp only [one_sum,sum_const,card_univ,nsmul_eq_mul]
  ring

end ClassicalPick

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
