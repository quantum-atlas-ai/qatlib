/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Signs.Turn
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact sign sample space and joint fair-coin law
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Signs

variable {n : ℕ}

variable (T : Finset (Triple n))

/-- The sign vector recovered from a realized instance on the fixed support. -/
def decode (A : E3Instance n) : T → Bool := fun i => decide (A.d i.val = 1)

/-- Each sign table is recovered without losing any coordinates. -/
theorem decode_assign (ε : T → Bool) : decode T (ofAssign T ε) = ε := by
  funext i
  cases e : ε i <;> simp [decode,ofAssign,i.property,e]

/-- Conversely every permitted instance on T is obtained from its signs. -/
theorem realize (A : E3Instance n) (h : presentTriples A = T) :
    ofAssign T (decode T A) = A := by
  suffices hu : (ofAssign T (decode T A)).d = A.d by
    have ext (a b : E3Instance n) (e : a.d = b.d) : a = b := by
      cases a
      cases b
      congr
    exact ext _ _ hu
  funext p
  by_cases hp : p ∈ T
  · have hn : A.d p ≠ 0 := (Finset.mem_filter.mp (h.symm ▸ hp : p ∈ presentTriples A)).2
    rcases A.dval p with e|e|e
    · simp [ofAssign,decode,hp,e]
    · exact (hn e).elim
    · simp [ofAssign,decode,hp,e]
  · have hz : A.d p = 0 := by
      by_contra hn
      exact hp (h ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩ : p ∈ presentTriples A))
    simp [ofAssign,hp,hz]

/-- Sign assignments enumerate instances on this support exactly once. -/
def realizations : (T → Bool) ≃ {A : E3Instance n // presentTriples A = T} where
  toFun ε := ⟨ofAssign T ε,present ε⟩
  invFun A := decode T A.val
  left_inv := decode_assign T
  right_inv A := Subtype.ext (realize T A.val A.property)

/-- The paper's cardinality counts the instances themselves. -/
theorem number : Nat.card {A : E3Instance n // presentTriples A = T} = 2^T.card := by
  rw [Nat.card_congr (realizations T).symm,Nat.card_eq_fintype_card]
  simp

/-- Product tests factor into the fair two-point means. This characterizes
independence even when the clauses share variables. -/
theorem fair (f : T → Bool → ℝ) :
    (∑ ε : T → Bool, assignWeight T * ∏ i, f i (ε i)) =
      ∏ i, (f i true + f i false) / 2 := by
  rw [← Finset.mul_sum,← Fintype.prod_sum,Finset.prod_div_distrib]
  simp [assignWeight,div_eq_inv_mul]

end Qatlib.Papers.QAOABddOcc14.MainResults.Signs
