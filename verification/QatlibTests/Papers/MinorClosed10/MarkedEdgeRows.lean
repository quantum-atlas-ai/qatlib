/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibTests.Papers.MinorClosed10.MinorModelRows
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


/-! # Label-sensitive properties admitted by the old graph-property interface

The fixed paper assumes isomorphism-invariant graph properties. The old
interface and its same-vertex-set subgraph closure omit that restriction.
The following actual property depends on a distinguished pair of labels.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Filter
namespace QatlibTests.Papers.MinorClosed10.MarkedEdgeRows
open Qatlib.Papers.MinorClosed10.MainResults

/-- Choose one of two distinct vertices using the actual finite labelled enumeration. -/
def firstVert (V : Type) [Fintype V] (h : 2 ≤ Fintype.card V) (i : Fin 2) : V :=
  (Fintype.equivFin V).symm (Fin.castLE h i)

/-- The two chosen vertices are distinct whenever the underlying type has at least two elements. -/
theorem firstDistinct (V : Type) [Fintype V] (h : 2 ≤ Fintype.card V) :
    firstVert V h 0 ≠ firstVert V h 1 := by
  apply (Fintype.equivFin V).symm.injective.ne
  exact (Fin.castLE_injective h).ne (by decide : (0 : Fin 2) ≠ 1)

/-- The label-dependent property that the distinguished edge is absent. -/
def markedAbsent : GraphProperty := fun V _ _ G =>
  ∀ h : 2 ≤ Fintype.card V, ¬G.Adj (firstVert V h 0) (firstVert V h 1)

/-- This actual property satisfies the old same-label subgraph-closure contract. -/
theorem markedClosed : SubgraphClosed markedAbsent := by
  intro n G H hG hHG h hH
  exact hG h (hHG hH)

/-- The empty and complete graphs witness nontriviality in every dimension at least two. -/
theorem markedNontriv : IsNontrivial markedAbsent := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hc : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  constructor
  · refine ⟨⊥, ?_⟩
    intro h
    simp
  · refine ⟨⊤, ?_⟩
    intro h
    exact h hc (by simpa using firstDistinct (Fin n) hc)

/-- An actual deterministic tree reads only the distinguished adjacency bit. -/
def markedTree (n : ℕ) : DetTree n :=
  if h : 2 ≤ Fintype.card (Fin n) then
    .query (firstVert (Fin n) h 0, firstVert (Fin n) h 1) (.leaf false) (.leaf true)
  else .leaf true

/-- The genuine deterministic adjacency tree decides the label-dependent property exactly. -/
theorem markedEval (n : ℕ) (G : SimpleGraph (Fin n)) :
    (markedTree n).eval G = decide (markedAbsent (Fin n) G) := by
  by_cases h : 2 ≤ n
  · simp [markedTree, markedAbsent, Fintype.card_fin, h, DetTree.eval]
  · simp [markedTree, markedAbsent, Fintype.card_fin, h, DetTree.eval]

/-- The actual deterministic tree has depth at most one for every input dimension. -/
theorem markedDepth (n : ℕ) : (markedTree n).depth ≤ 1 := by
  unfold markedTree
  split_ifs <;> simp [DetTree.depth]

/-- A zero-random-bit choice of the actual depth-one tree gives the old randomized cost at most one. -/
theorem markedRc (n : ℕ) : Rc markedAbsent n ≤ 1 := by
  let S : Set ℝ := {d | ∃ (k : ℕ) (t : (Fin k → Bool) → DetTree n),
    (∀ G : SimpleGraph (Fin n),
      (((Finset.univ.filter (fun r : Fin k → Bool =>
        (t r).eval G = decide (markedAbsent (Fin n) G))).card : ℝ) /
        (Fintype.card (Fin k → Bool) : ℝ)) ≥ (2 : ℝ)/3) ∧
    (∀ r : Fin k → Bool, ((t r).depth : ℝ) ≤ d)}
  change sInf S ≤ 1
  apply csInf_le
  · refine ⟨0, ?_⟩
    intro d hd
    obtain ⟨k, t, _ht, hdepth⟩ := hd
    exact (Nat.cast_nonneg ((t (fun _ => false)).depth)).trans (hdepth _)
  · refine ⟨0, (fun _ => markedTree n), ?_, ?_⟩
    · intro G
      simp only [markedEval]
      norm_num
    · intro r
      exact_mod_cast markedDepth n

/-- The actual one-query randomized bound rules out the old quadratic lower-bound conclusion. -/
theorem notRcSquare : ¬IsBigOmega (Rc markedAbsent) (npow 2) := by
  rintro ⟨c, hc, he⟩
  have ev : ∀ᶠ n : ℕ in atTop, c*(n : ℝ)^2 ≤ 1 := by
    filter_upwards [he] with n hn
    have hpow : npow 2 n = (n : ℝ)^2 := by simp [npow]
    rw [hpow] at hn
    exact hn.trans (markedRc n)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ev
  obtain ⟨n, hn⟩ := exists_nat_gt (max (N : ℝ) (max 1 (1/c)))
  have hnN : N ≤ n := by
    exact_mod_cast (le_of_lt ((le_max_left (N : ℝ) (max 1 (1/c))).trans_lt hn))
  have hn1 : (1 : ℝ) ≤ n := le_of_lt
    (((le_max_left 1 (1/c)).trans (le_max_right (N : ℝ) (max 1 (1/c)))).trans_lt hn)
  have hnc : 1/c < (n : ℝ) :=
    ((le_max_right 1 (1/c)).trans (le_max_right (N : ℝ) (max 1 (1/c)))).trans_lt hn
  have hcn : 1 < c*(n : ℝ) := by
    have hmul := (div_lt_iff₀ hc).mp hnc
    simpa only [mul_comm] using hmul
  have hbig : 1 < c*(n : ℝ)^2 := by
    calc
      1 < c*(n : ℝ) := hcn
      _ ≤ (c*(n : ℝ))*(n : ℝ) :=
        le_mul_of_one_le_right (mul_nonneg hc.le (Nat.cast_nonneg n)) hn1
      _ = c*(n : ℝ)^2 := by ring
  exact (not_le_of_gt hbig) (hN n hnN)

/-- The entire old Theorem3.3 triple fails for a label-dependent property admitted by its premises. -/
theorem source33False : ¬(∀ P : GraphProperty, IsNontrivial P → SubgraphClosed P →
    IsBigOmega (Qc P) (npow 1) ∧ IsBigTheta (Rc P) (npow 2) ∧
      IsBigTheta (Dc P) (npow 2)) := by
  intro h
  exact notRcSquare ((h markedAbsent markedNontriv markedClosed).2.1.2)

end QatlibTests.Papers.MinorClosed10.MarkedEdgeRows
