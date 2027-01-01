/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Two different geometric tests from the classical sparse model

At every point we use a forbidden overlap interval for all high-energy
pairs. At the independent endpoint the additional low-overlap property
is required. Neither condition concerns any algorithm.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Regular
open scoped BigOperators Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Successful assignments for one signed energy function. -/
def near (θ : ℝ) (f : (V → Bool) → ℝ) :=
  Finset.univ.filter fun x => θ * Fintype.card V ≤ f x

/-- The forbidden interval is avoided by every near-optimal pair. -/
def avoids (a b θ : ℝ) (f g : (V → Bool) → ℝ) :=
  gap (near θ f) (near θ g) a b

/-- Separate endpoint hypothesis on the classical solution sets. -/
def separated (a θ : ℝ) (f g : (V → Bool) → ℝ) :=
  ∀ x ∈ near θ f, ∀ y ∈ near θ g, overlap x y ≤ a

/-- An upper bound on the two-replica energy with overlap at least
a implies the required endpoint condition. -/
theorem separated_of_energy {f g : (V → Bool) → ℝ} {a θ : ℝ}
    (h : ∀ x y, a ≤ overlap x y → f x + g y < 2 * θ * Fintype.card V) :
    separated a θ f g := by
  intro x hx y hy
  apply le_of_not_gt
  intro ho
  linarith only [h x y ho.le,(Finset.mem_filter.mp hx).2,(Finset.mem_filter.mp hy).2]

/-- All classical tests applicable at point i of a grid of length L. -/
def meets (a b θ : ℝ) (L i : ℕ) (f g : (V → Bool) → ℝ) :=
  avoids a b θ f g ∧ (i = L → separated a θ f g)

/-- Indicator event for the classical test failure. -/
def violates (a b θ : ℝ) (L i : ℕ) : Test V := fun f g => ¬meets a b θ L i f g

/-- Small enough marginal error for one of two tests at one point. -/
def tolerance (L : ℕ) : ℝ := 1 / (4 * ((L:ℝ)+1))

/-- The total allowed error is strictly less than one. -/
theorem tolerance_sum (L : ℕ) :
    (∑ _i ∈ Finset.range (L+1), (tolerance L + tolerance L)) < 1 := by
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range,Nat.cast_add,Nat.cast_one]
  unfold tolerance
  field_simp
  linarith [Nat.cast_nonneg (α := ℝ) L]

/-- Simultaneous satisfaction of finite tests from a strict union
bound. There is no independence requirement across tests. -/
theorem simultaneous {I : Type} [Fintype I] [Nonempty I] {L : ℕ} (P Q : ℕ → I → Prop)
    (hp : ∀ i ≤ L, chance (fun z => ¬ P i z) ≤ tolerance L)
    (hq : ∀ i ≤ L, chance (fun z => ¬ Q i z) ≤ tolerance L) :
    ∃ z, ∀ i ≤ L, P i z ∧ Q i z := by
  by_contra! h
  have hl (z : I) : 1 ≤ ∑ i ∈ Finset.range (L+1), flag (¬(P i z ∧ Q i z)) := by
    obtain ⟨i,hi,hh⟩ := h z
    have hn : ¬(P i z ∧ Q i z) := fun hz => hh hz.1 hz.2
    rw [← flag_one hn]
    exact Finset.single_le_sum (f := fun i => flag (¬(P i z ∧ Q i z)))
      (fun _ _ => flag_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hs := Finset.expect_le_expect (s := Finset.univ) fun z _ => hl z
  rw [Fintype.expect_const,Finset.expect_sum_comm] at hs
  refine (tolerance_sum L).not_ge (hs.trans (Finset.sum_le_sum fun i hi => ?_))
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  exact (failure_pair (P i) (Q i)).trans (add_le_add (hp i hi') (hq i hi'))

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
