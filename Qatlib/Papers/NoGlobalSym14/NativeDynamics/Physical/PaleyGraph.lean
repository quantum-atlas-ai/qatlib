/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.PaleySum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Vertices and degrees of the Paley graph of order four a plus one

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph


namespace Paley

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {x y z : F} {a : ℕ}

omit [DecidableEq F] in
/-- A field with 4a+1 elements has odd characteristic. -/
theorem odd (h : Fintype.card F = 4*a+1) : ringChar F ≠ 2 := by
  intro he
  have := FiniteField.even_card_of_char_two he
  omega

/-- Reversing the endpoints does not change the character. -/
theorem reverse (h : Fintype.card F = 4*a+1) (x y : F) :
    quadraticChar F (x-y) = quadraticChar F (y-x) := by
  have hm : quadraticChar F (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).2
      (FiniteField.isSquare_neg_one_iff.mpr (by omega))
  rw [show x-y = -1*(y-x) by ring,map_mul,hm,one_mul]

/-- Edges are exactly the nonzero square differences. -/
def graph (h : Fintype.card F = 4*a+1) : SimpleGraph F where
  Adj x y := quadraticChar F (y-x) = 1
  symm := by
    constructor
    exact fun x y hx => (reverse h x y).trans hx
  loopless := by
    constructor
    intro x
    simp

/-- Comparison of the character with the integer one decides adjacency. -/
instance graphDecidable (h : Fintype.card F = 4*a+1) : DecidableRel (graph h).Adj :=
  fun x y => inferInstanceAs (Decidable (quadraticChar F (y-x) = 1))

/-- Equivalence with the square-difference convention for the Paley graph. -/
theorem edge (h : Fintype.card F = 4*a+1) (x y : F) :
    (graph h).Adj x y ↔ x ≠ y ∧ IsSquare (y-x) := by
  by_cases e : x = y
  · simp [e]
  · exact (quadraticChar_one_iff_isSquare (sub_ne_zero.mpr (Ne.symm e))).trans
      (and_iff_right e).symm

/-- The translate of the quadratic character has mean zero. -/
theorem mean (h : Fintype.card F = 4*a+1) (x : F) :
    ∑ z, quadraticChar F (z-x) = 0 :=
  ((Equiv.subRight x).sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero (odd h))

/-- Twice the adjacency indicator, with the zero difference removed. -/
theorem indicator (h : Fintype.card F = 4*a+1) (x z : F) :
    2*(if (graph h).Adj x z then (1:ℤ) else 0) =
    1 + quadraticChar F (z-x) - (if z = x then 1 else 0) := by
  change 2*(if quadraticChar F (z-x) = 1 then (1:ℤ) else 0) = _
  by_cases e : z = x
  · simp [e]
  rcases quadraticChar_dichotomy (sub_ne_zero.mpr e) with he|he <;> norm_num [he,e]

/-- Number of neighbors in every row. -/
theorem regular (h : Fintype.card F = 4*a+1) : (graph h).IsRegularOfDegree (2*a) := by
  intro x
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun z _ => indicator h x z)
  rw [← Finset.mul_sum,Finset.sum_boole,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,h,mean h,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _),
    nsmul_eq_mul] at he
  rw [← card_neighborSet_eq_degree]
  change Fintype.card {z // (graph h).Adj x z} = 2*a
  rw [Fintype.card_subtype]
  omega

end Paley

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
