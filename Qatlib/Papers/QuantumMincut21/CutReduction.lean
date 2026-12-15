/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Discrete.Access.MincutOracles.QueryModels
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The two-clique matrix lower-bound reduction

In Theorem 35 of [ApersLee21], two heavy cliques are joined by bit-weighted
edges incident to every left vertex except a distinguished one. A matrix query
is either a fixed response or one input-bit response. An internal clique cut
costs at least the distinguished star threshold. The minimum cut therefore
reveals whether the bridge weight is below that threshold. The bit-query lower
bound and coherent input encoding for the counting promise of the
[locked paper](https://arxiv.org/pdf/2011.09823v3) are separate inputs.
-/

open scoped BigOperators Classical

namespace Qatlib.Papers.QuantumMincut21.CutReduction

variable {L R : Type*}

/-- The possible source of a lower-bound matrix answer. -/
inductive MatrixResponse (L R : Type*) where
  | fixed (weight : ℕ)
  | bridge (left : L) (right : R)

/-- Classify an address as fixed, or as one coordinate of the bridge input. -/
def matrixResponse [DecidableEq L] [DecidableEq R] (root : L) (τ : ℕ) :
    L ⊕ R → L ⊕ R → MatrixResponse L R
  | .inl u, .inl v => .fixed (if u = v then 0 else τ)
  | .inr u, .inr v => .fixed (if u = v then 0 else τ)
  | .inl u, .inr v => if u = root then .fixed 0 else .bridge u v
  | .inr v, .inl u => if u = root then .fixed 0 else .bridge u v

/-- A bridge coordinate contributes its bit as a unit-weight edge. -/
def bridgeBitWeight (bits : L → R → Bool) (u : L) (v : R) : ℕ := if bits u v then 1 else 0

/-- The fixed branch uses no bit response and the bridge branch uses one. -/
def MatrixResponse.read (bits : L → R → Bool) : MatrixResponse L R → ℕ × ℕ
  | .fixed w => (w, 0)
  | .bridge u v => (bridgeBitWeight bits u v, 1)

/-- Every matrix address needs at most one bit response. -/
theorem MatrixResponse.read_queries_le_one (bits : L → R → Bool) (q : MatrixResponse L R) :
    (q.read bits).2 ≤ 1 := by cases q <;> simp [MatrixResponse.read]

variable [Fintype L] [Fintype R]

/-- Vertices whose Boolean shore label equals `b`. -/
def verticesOn {X : Type*} [Fintype X] (shore : X → Bool) (b : Bool) : Finset X :=
  Finset.univ.filter fun u => shore u = b

/-- The cardinalities of both shores sum to the size of their vertex set. -/
theorem card_verticesOn_add {X : Type*} [Fintype X] (shore : X → Bool) :
    (verticesOn shore true).card + (verticesOn shore false).card = Fintype.card X := by
  classical
  have hu : verticesOn shore true ∪ verticesOn shore false = Finset.univ := by
    ext u
    cases h : shore u <;> simp [verticesOn, h]
  have hd : Disjoint (verticesOn shore true) (verticesOn shore false) := by
    refine Finset.disjoint_left.mpr fun u hu' hv' => ?_
    have ht := (Finset.mem_filter.mp hu').2
    have hf := (Finset.mem_filter.mp hv').2
    rw [ht] at hf
    contradiction
  rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ]

/-- A clique cut counts one edge for each pair with one endpoint on each side. -/
def cliqueCut {X : Type*} [Fintype X] (τ : ℕ) (shore : X → Bool) : ℕ :=
  τ * ((verticesOn shore true).card * (verticesOn shore false).card)

/-- A cut splits a block when both Boolean labels occur on it. -/
def Splits {X : Type*} (shore : X → Bool) : Prop := Function.Surjective shore

/-- Positive side lengths attain at least the singleton crossing-pair count. -/
private theorem add_sub_one_le_mul (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : a + b - 1 ≤ a * b := by
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b => rw [Nat.succ_mul, Nat.mul_succ]; omega

/-- Splitting a heavy clique costs at least the weight of a singleton cut. -/
theorem cliqueCut_ge_star {X : Type*} [Fintype X] (τ : ℕ) (shore : X → Bool)
    (hs : Splits shore) : τ * (Fintype.card X - 1) ≤ cliqueCut τ shore := by
  obtain ⟨u, hu⟩ := hs true
  obtain ⟨v, hv⟩ := hs false
  have ht : 0 < (verticesOn shore true).card := Finset.card_pos.mpr ⟨u, by simp [verticesOn, hu]⟩
  have hf : 0 < (verticesOn shore false).card := Finset.card_pos.mpr ⟨v, by simp [verticesOn, hv]⟩
  have h := add_sub_one_le_mul _ _ ht hf
  rw [card_verticesOn_add] at h
  exact Nat.mul_le_mul_left τ h

/-- If a shore does not split a block, its label is constant on that block. -/
theorem const_of_not_splits {X : Type*} (shore : X → Bool) (h : ¬Splits shore) :
    ∃ b, ∀ v, shore v = b := by
  by_cases ht : ∃ v, shore v = true
  · refine ⟨true, fun v => ?_⟩
    cases hv : shore v
    · exact (h fun b => by cases b; exact ⟨v, hv⟩; exact ht).elim
    · rfl
  · exact ⟨false, fun v => by cases hv : shore v; rfl; exact (ht ⟨v, hv⟩).elim⟩

variable [DecidableEq L]

/-- Cut contribution of the bridges from nonroot left vertices to the right block. -/
def bridgeCut (root : L) (bits : L → R → Bool) (left : L → Bool) (right : R → Bool) : ℕ :=
  ∑ p : L × R, if p.1 ≠ root ∧ left p.1 ≠ right p.2 then bridgeBitWeight bits p.1 p.2 else 0

/-- The number of one bits on the nonroot bridge indices. -/
def bridgeWeight (root : L) (bits : L → R → Bool) : ℕ :=
  ∑ p : L × R, if p.1 ≠ root then bridgeBitWeight bits p.1 p.2 else 0

/-- The actual cut weight is the sum of the two clique cuts and the bridge cut. -/
def gadgetCut (root : L) (τ : ℕ) (bits : L → R → Bool) (left : L → Bool) (right : R → Bool) : ℕ :=
  cliqueCut τ left + cliqueCut τ right + bridgeCut root bits left right

/-- The whole-block cut has exactly the bridge weight. -/
theorem gadgetCut_blocks (root : L) (τ : ℕ) (bits : L → R → Bool) (b : Bool) :
    gadgetCut root τ bits (fun _ => b) (fun _ => !b) = bridgeWeight root bits := by
  cases b <;> simp [gadgetCut, cliqueCut, verticesOn, bridgeCut, bridgeWeight]

/-- The root singleton cut has exactly the left clique's singleton weight. -/
theorem gadgetCut_root (root : L) (τ : ℕ) (bits : L → R → Bool) :
    gadgetCut root τ bits (fun u => decide (u = root)) (fun _ => false) =
      τ * (Fintype.card L - 1) := by
  classical
  have ht : verticesOn (fun u => decide (u = root)) true = {root} := by
    ext u
    simp [verticesOn]
  have hc := card_verticesOn_add (fun u => decide (u = root))
  rw [ht, Finset.card_singleton] at hc
  have hf : (verticesOn (fun u => decide (u = root)) false).card = Fintype.card L - 1 := by omega
  have hb : bridgeCut root bits (fun u => decide (u = root)) (fun _ => false) = 0 := by
    simp [bridgeCut]
  unfold gadgetCut cliqueCut
  rw [ht, Finset.card_singleton, hf, hb]
  simp [verticesOn]

/-- Every nontrivial cut is at least the minimum of the whole-block cut and the root star. -/
theorem gadget_cut_min_lower (root : L) (τ : ℕ) (bits : L → R → Bool)
    (hsize : Fintype.card L ≤ Fintype.card R) (left : L → Bool) (right : R → Bool)
    (hvalid : Splits (Sum.elim left right)) :
    min (bridgeWeight root bits) (τ * (Fintype.card L - 1)) ≤ gadgetCut root τ bits left right := by
  by_cases hL : Splits left
  · have hlo := cliqueCut_ge_star τ left hL
    exact (min_le_right _ _).trans (hlo.trans (by unfold gadgetCut; omega))
  by_cases hR : Splits right
  · have hlo := cliqueCut_ge_star τ right hR
    have hle : τ * (Fintype.card L - 1) ≤ cliqueCut τ right :=
      (Nat.mul_le_mul_left τ (Nat.sub_le_sub_right hsize 1)).trans hlo
    exact (min_le_right _ _).trans (hle.trans (by unfold gadgetCut; omega))
  obtain ⟨a, ha⟩ := const_of_not_splits left hL
  obtain ⟨b, hb⟩ := const_of_not_splits right hR
  have hne : b = !a := by
    obtain ⟨v, hv⟩ := hvalid (!a)
    rcases v with u | v
    · have hbad : a = !a := (ha u).symm.trans hv
      cases a <;> contradiction
    · exact (hb v).symm.trans hv
  have hle : left = fun _ => a := funext ha
  have hre : right = fun _ => !a := funext fun v => (hb v).trans hne
  rw [hle, hre, gadgetCut_blocks]
  exact min_le_left _ _

/-- A valid shore attains the lower bound, so the gadget minimum is exactly the smaller of
the bridge weight and distinguished star weight. -/
theorem gadget_cut_min_attained [Nonempty R] (root : L) (τ : ℕ) (bits : L → R → Bool) :
    ∃ (left : L → Bool) (right : R → Bool), Splits (Sum.elim left right) ∧
      gadgetCut root τ bits left right = min (bridgeWeight root bits) (τ * (Fintype.card L - 1)) := by
  let v : R := Classical.choice inferInstance
  by_cases h : bridgeWeight root bits ≤ τ * (Fintype.card L - 1)
  · refine ⟨fun _ => true, fun _ => false, ?_, ?_⟩
    · intro b
      cases b
      · exact ⟨.inr v, rfl⟩
      · exact ⟨.inl root, rfl⟩
    · simpa only [min_eq_left h, Bool.not_true] using gadgetCut_blocks root τ bits true
  · refine ⟨fun u => decide (u = root), fun _ => false, ?_, ?_⟩
    · intro b
      cases b
      · exact ⟨.inr v, rfl⟩
      · exact ⟨.inl root, by simp⟩
    · simpa only [min_eq_right (Nat.le_of_lt (Nat.lt_of_not_le h))] using gadgetCut_root root τ bits

/-- The threshold distinguishes the two bridge Hamming weights used by the lower bound. -/
theorem threshold_iff (k bridge : ℕ) (hk : 0 < k) (h : bridge = k - 1 ∨ bridge = k + 1) :
    min bridge k < k ↔ bridge = k - 1 := by
  rcases h with rfl | rfl
  · rw [min_eq_left (Nat.sub_le _ _)]
    omega
  · rw [min_eq_right (Nat.le_succ _)]
    omega

/-- In the upper-bound argument of Theorem 19, every original minimum shore passes the
sparsifier's `(1 + 3ε)` filter for nonnegative cut error at most one third. -/
theorem minimum_shore_passes_filter (ε originalMinimum sparseMinimum sparseCut : ℝ)
    (he : 0 ≤ ε) (he' : 3 * ε ≤ 1) (hpos : 0 ≤ originalMinimum)
    (hlo : (1 - ε) * originalMinimum ≤ sparseMinimum)
    (hhi : sparseCut ≤ (1 + ε) * originalMinimum) :
    sparseCut ≤ (1 + 3 * ε) * sparseMinimum := by
  have hfactor : 1 + ε ≤ (1 + 3 * ε) * (1 - ε) := by
    nlinarith only [mul_nonneg he (sub_nonneg.mpr he')]
  calc
    sparseCut ≤ (1 + ε) * originalMinimum := hhi
    _ ≤ ((1 + 3 * ε) * (1 - ε)) * originalMinimum := mul_le_mul_of_nonneg_right hfactor hpos
    _ = (1 + 3 * ε) * ((1 - ε) * originalMinimum) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by linarith only [he])

/-- The upper endpoint in Theorem 35 is equivalent to fitting twice the
weight parameter plus one vertex into the smaller clique. -/
theorem matrix_lower_bound_range_iff (n τ : ℕ) :
    1 ≤ τ ∧ τ ≤ (n / 2 - 1) / 2 ↔ 1 ≤ τ ∧ 2 * τ + 1 ≤ n / 2 := by
  omega

/-- Eight vertices and weight bound two meet the abstract's parameter range
while falling outside the two-clique lower-bound theorem. -/
theorem matrix_lower_bound_range_example :
    1 ≤ (2 : ℕ) ∧ 2 ≤ 8 ∧ (8 / 2 - 1) / 2 < 2 := by
  decide

end Qatlib.Papers.QuantumMincut21.CutReduction
