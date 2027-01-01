/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Greedy.Derivative
public import Qatlib.Papers.QAOACSP16.MainResults.Greedy.Average
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Exact frequencies of fixed restrictions

The same uniform cube calculation counts active clauses in a
random partition and witnesses the presence of a nonzero Boolean
derivative under random frozen assignments.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Greedy

open PredicateFour.CSPModel PredicateFour.Typicality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}

/-- Two Boolean settings agree at the indicated coordinates. -/
abbrev matchOn (S : Finset V) (x y : V → Bool) : Prop := ∀ v ∈ S, y v = x v

/-- Probability that a random register takes prescribed values on S. -/
theorem match_probability (S : Finset V) (x : V → Bool) :
    uniformCube.expect (fun y => if matchOn S x y then (1:ℝ) else 0) = 1/2^S.card := by
  let g (v : V) (b : Bool) : ℝ := if v ∈ S then (if b = x v then 1 else 0) else 1
  have hg (y : V → Bool) : (if matchOn S x y then (1:ℝ) else 0) = ∏ v, g v (y v) := by
    by_cases h : matchOn S x y
    · rw [ite_eq_left h]
      exact (Finset.prod_eq_one fun v _ => by
        by_cases hv : v ∈ S
        · simp [g,hv,h v hv]
        · simp [g,hv]).symm
    · rw [ite_eq_right h]
      unfold matchOn at h
      push Not at h
      obtain ⟨v,hv,he⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ v) (by simp [g,hv,he])).symm
  have hp (v : V) : (∑ b, (1:ℝ)/2 * g v b) = if v ∈ S then 1/2 else 1 := by
    by_cases h : v ∈ S <;> unfold g <;> cases x v <;> norm_num [h,Fintype.sum_bool]
  rw [FinDist.expect]
  simp only [uniformCube,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,hg]
  have he (y : V → Bool) : 1/(2:ℝ)^Fintype.card V * ∏ v, g v (y v) =
      ∏ v, (1:ℝ)/2 * g v (y v) := by
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,div_pow,one_pow]
  simp only [he]
  rw [← Fintype.prod_sum (fun v b => (1:ℝ)/2 * g v b)]
  simp only [hp,← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.prod_const,div_pow,one_pow]

/-- A lower bound valid for all scopes of size at most k. -/
theorem match_lower {S : Finset V} (h : S.card ≤ k) (x : V → Bool) :
    1/(2:ℝ)^k ≤ uniformCube.expect (fun y => if matchOn S x y then (1:ℝ) else 0) := by
  rw [match_probability]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

/-- A uniform lower bound for the derivative second moment. -/
def floor (k : ℕ) := (1/(2:ℝ)^k) / 4

/-- Booleanity supplies an explicit derivative floor at any
essential site of a bounded-size predicate. -/
theorem slope_floor (Q : Predicate V) (j : V) (h : ∀ x, Q.val x = 0 ∨ Q.val x = 1)
    (hw : Q.scope.card ≤ k) (he : essential Q j) :
    floor k ≤ uniformCube.expect (fun y => slope Q j y ^ 2) := by
  obtain ⟨x,hx⟩ := he
  have hv : slope Q j x ^ 2 = 1/4 := by
    unfold slope at hx ⊢
    rcases h (Function.update x j true) with h₁|h₁ <;>
      rcases h (Function.update x j false) with h₂|h₂ <;>
      norm_num [h₁,h₂] at hx <;> norm_num [h₁,h₂]
  have hp (y : V → Bool) : (1:ℝ)/4 * (if matchOn Q.scope x y then 1 else 0) ≤
      slope Q j y ^ 2 := by
    split
    · next hy =>
      have hs := slice_eq Q j (x := y) (y := x) (fun i hi _ => hy i hi)
      rw [show slope Q j y = slope Q j x by rw [slope,slope,hs,hs],hv,mul_one]
    · rw [mul_zero]
      exact sq_nonneg _
  refine le_trans ?_ (Avg.mono uniformCube hp)
  rw [Avg.mul,floor]
  linarith only [match_lower hw x]

end Qatlib.Papers.QAOACSP16.MainResults.Greedy
