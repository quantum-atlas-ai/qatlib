/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.Clause
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Every sampled predicate has a nonzero coefficient at the full scope

The two single-bit shifts negate the auxiliary character. The signed
sum of the three exceptional rows therefore has magnitude one, as
does the character of the single exceptional row.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Holes

open PredicateFour.CSPModel PredicateFour.CSPFamily PredicateFour.Typicality
open TypicalQaoa.QaoaState Greedy

variable {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) (a b : V)

/-- A row has the value of its character at the prescribed assignment,
scaled by the row probability. -/
theorem row_coeff (t : V → Bool) :
    Walsh.coeff (row S t) S = charFun S t * (1/2^S.card) := by
  have he (x : V → Bool) : row S t x * charFun S x = charFun S t * row S t x := by
    unfold row
    split
    · next h =>
      rw [one_mul,mul_one]
      exact Finset.prod_congr rfl fun i hi => congrArg sgn (h i hi)
    · rw [mul_zero,zero_mul]
  rw [Walsh.coeff,funext he,uniformExpect_smul,← Partition.normalized,probability]

/-- The auxiliary projection cannot vanish for either override pattern. -/
theorem hole_coeff (ha : a ∈ S) (hb : b ∈ S) (p : Bool) (t : V → Bool) :
    Walsh.coeff (hole S a b p t) S = sgn p * charFun S t * (1/2^S.card) := by
  have h (f g : (V → Bool) → ℝ) :
      Walsh.coeff (fun x => f x + g x) S = Walsh.coeff f S + Walsh.coeff g S := by
    simp only [Walsh.coeff,add_mul,uniformExpect_add]
  unfold hole
  cases p
  · simp only [Bool.false_eq_true,ite_false,h,row_coeff,charFun_flipAt,
      ite_eq_left ha,ite_eq_left hb,sgn_false]
    ring
  · simp only [ite_true,add_zero,row_coeff,sgn_true,one_mul]

variable (j : V)

/-- Exact full coefficient under both signs. The value is randomized by
the independent translation, which determines its final character. -/
theorem full (ha : a ∈ S) (hb : b ∈ S) (hj : j ∉ S) (q : Bool × (V → Bool)) :
    Walsh.coeff (clause j S a b q).val (insert j S) =
      -(charFun S q.2) * (1/2^S.card) / 2 := by
  have he := Bonami.odd_coeff j (clause j S a b q).val S
  rw [ite_eq_right hj,← MeanRule.odd,funext (derivative j S a b hj q),
    Walsh.smul,Walsh.sub,Walsh.constant _ ⟨a,ha⟩,hole_coeff S a b ha hb] at he
  rw [← he]
  cases q.1 <;> simp only [sgn_true,sgn_false] <;> ring

/-- The full projection is nonzero on every table of the input law. -/
theorem top (ha : a ∈ S) (hb : b ∈ S) (hj : j ∉ S) (q : Bool × (V → Bool)) :
    Walsh.coeff (clause j S a b q).val (insert j S) ≠ 0 := by
  rw [full _ _ _ j ha hb hj]
  have hn : charFun S q.2 ≠ 0 := fun h => by
    have hh := Walsh.abs_char S q.2
    simp [h] at hh
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hn) (by positivity)) (by norm_num)

end Qatlib.Papers.QAOACSP16.MainResults.Holes
