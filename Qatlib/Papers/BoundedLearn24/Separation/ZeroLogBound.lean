/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! The small-edge endpoint of [FerberHardiman24], Theorem 1.3. -/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.BoundedLearn24.Separation

/-- Two different two-edge stars on four marked vertices with any number of
additional isolated vertices. Each set is an undirected graph edge list. -/
def twoStarEdges (n : ℕ) (second : Bool) : Finset (Sym2 (Fin 4 ⊕ Fin n)) :=
  let center : Fin 4 := if second then 3 else 0
  {Sym2.mk (Sum.inl center) (Sum.inl 1), Sym2.mk (Sum.inl center) (Sum.inl 2)}


@[local simp] private theorem marked_edge_eq (n : ℕ) {a b c d : Fin 4} :
    Sym2.mk (Sum.inl a : Fin 4 ⊕ Fin n) (Sum.inl b) =
      Sym2.mk (Sum.inl c) (Sum.inl d) ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp

/-- For either input, there are two edges and the maximum degree is two. -/
theorem two_star_size_degree (n : ℕ) (second : Bool) :
    (twoStarEdges n second).card = 2 ∧
    (∀ e ∈ twoStarEdges n second, ¬e.IsDiag) ∧
    (∀ v, ((twoStarEdges n second).filter (fun e => v ∈ e)).card ≤ 2) ∧
    ∃ v, ((twoStarEdges n second).filter (fun e => v ∈ e)).card = 2 := by
  have hc : (twoStarEdges n second).card = 2 := by
    cases second <;> simp [twoStarEdges, Finset.card_insert_of_notMem]
  refine ⟨hc, ?_, ?_, ?_⟩
  · intro e he
    cases second <;> simp [twoStarEdges] at he
    all_goals
      rcases he with rfl | rfl <;> simp [Sym2.mk_isDiag_iff]
  · intro v
    rw [← hc]
    apply Finset.card_filter_le
  · refine ⟨Sum.inl (if second then 3 else 0), ?_⟩
    rw [Finset.filter_eq_self.2 ?_]
    · exact hc
    · intro e he
      cases second <;> simp [twoStarEdges] at he
      all_goals
        rcases he with rfl | rfl <;> exact Sym2.mem_mk_left _ _

/-- The hidden edge sets in the two degree-two instances differ. -/
theorem two_star_distinct (n : ℕ) : twoStarEdges n false ≠ twoStarEdges n true := by
  intro h
  let edge : Sym2 (Fin 4 ⊕ Fin n) := Sym2.mk (Sum.inl 0) (Sum.inl 1)
  have hm : edge ∈ twoStarEdges n false := by simp [edge, twoStarEdges]
  have hn : edge ∉ twoStarEdges n true := by simp [edge, twoStarEdges]
  exact hn (h ▸ hm)

/-- The logarithmic factor in the printed query bound vanishes at these
legal parameters, no matter how many isolated vertices are added. -/
theorem degree_two_log_factor :
    (2 : ℝ) * Real.sqrt 2 * Real.log (2 / 2) = 0 := by
  norm_num


/-- Algorithm 1's printed initial partition is empty at two edges and degree two. -/
theorem degree_two_empty_partition : Nat.floor (Real.sqrt ((2 : ℝ) / (2+1))) = 0 := by
  apply Nat.floor_eq_zero.2
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
  norm_num

/-- A fixed word with zero OR calls induces the same output distribution on
both stars. A normalized decoder cannot identify both with probability above one half. -/
theorem two_star_zero_call {I : Type*} [Fintype I] [DecidableEq I] (n : ℕ)
    (c : Circuit I) (hzero : QueryCount c = 0) (ψ : QState I)
    (U V : Matrix I I ℂ)
    (decode : QState I → Finset (Sym2 (Fin 4 ⊕ Fin n)) → ℝ)
    (hd : ∀ state g h, g ≠ h → decode state g + decode state h ≤ 1) :
    ¬ (1 / 2 < decode (Run U c ψ) (twoStarEdges n false) ∧
       1 / 2 < decode (Run V c ψ) (twoStarEdges n true)) := by
  rw [run_eq_of_queryCount_eq_zero U V c hzero ψ]
  rintro ⟨ha, hb⟩
  have h := hd (Run V c ψ) _ _ (two_star_distinct n)
  linarith

end Qatlib.Papers.BoundedLearn24.Separation
