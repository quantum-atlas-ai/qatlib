/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Distance shells and normalized states of the Johnson graph

[Wong, *Quantum Walk Search on Johnson Graphs*, arXiv:1601.04212v2,
Section 2.1](https://arxiv.org/html/1601.04212v2#S2.SS1).
The graph vertices are actual subsets of the symbol set. Splitting a
vertex into the part inside and the part outside the marked subset gives
the shell cardinality, and the disjoint shells give the normalized states
and their exact amplitudes in the full uniform state.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open Finset Matrix

namespace Qatlib.Papers.JohnsonWalk16.GraphSearch

/-- A Johnson vertex consists of exactly `k` of the `n` symbols. -/
abbrev JohnsonVertex (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

variable {n k : ℕ}

/-- The number of exchanges needed to change one vertex into the other. -/
def exchangeDistance (v w : JohnsonVertex n k) : ℕ := (v.1 \ w.1).card

/-- The actual Johnson graph, where one symbol exchange gives adjacency. -/
def johnsonGraph (n k : ℕ) : SimpleGraph (JohnsonVertex n k) where
  Adj v w := exchangeDistance v w = 1
  symm := by
    constructor
    intro v w h
    have hv := Finset.card_sdiff_add_card_inter v.1 w.1
    have hw := Finset.card_sdiff_add_card_inter w.1 v.1
    rw [v.2] at hv
    rw [Finset.inter_comm w.1 v.1, w.2] at hw
    unfold exchangeDistance at *
    omega
  loopless := by
    constructor
    intro v
    simp [exchangeDistance]

/-- Equation (2), counting the vertices of the actual graph. -/
theorem card_johnsonVertex (n k : ℕ) :
    Fintype.card (JohnsonVertex n k) = n.choose k := by
  let e : JohnsonVertex n k ≃ ↥((univ : Finset (Fin n)).powersetCard k) :=
    Equiv.subtypeEquivRight (fun s => by simp [Finset.mem_powersetCard])
  rw [Fintype.card_congr e]
  simp

/-- The size of the distance shell around the marked subset. -/
def shellCount (w : JohnsonVertex n k) (d : ℕ) : ℕ :=
  Fintype.card {v : JohnsonVertex n k // exchangeDistance v w = d}

private theorem disjoint_of_parts {w a b : Finset (Fin n)}
    (ha : a ⊆ w) (hb : b ⊆ univ \ w) : Disjoint a b :=
  Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp (hb hy)).2 (ha hx))

private theorem union_sdiff_of_parts {w a b : Finset (Fin n)}
    (ha : a ⊆ w) (hb : b ⊆ univ \ w) : (a ∪ b) \ w = b := by
  ext x
  have hbw : x ∈ b → x ∉ w := fun hx => (Finset.mem_sdiff.mp (hb hx)).2
  simp only [Finset.mem_sdiff, Finset.mem_union]
  exact ⟨fun ⟨hab, hw⟩ => hab.resolve_left (fun hx => hw (ha hx)),
    fun hx => ⟨Or.inr hx, hbw hx⟩⟩

private theorem union_inter_of_parts {w a b : Finset (Fin n)}
    (ha : a ⊆ w) (hb : b ⊆ univ \ w) : (a ∪ b) ∩ w = a := by
  ext x
  have hbw : x ∈ b → x ∉ w := fun hx => (Finset.mem_sdiff.mp (hb hx)).2
  simp only [Finset.mem_inter, Finset.mem_union]
  exact ⟨fun ⟨hab, hw⟩ => hab.resolve_right (fun hx => hbw hx hw),
    fun hx => ⟨Or.inl hx, ha hx⟩⟩

private def shellEquiv (w : JohnsonVertex n k) (d : ℕ) (hd : d ≤ k) :
    {v : JohnsonVertex n k // exchangeDistance v w = d} ≃
      ↥(w.1.powersetCard (k - d)) × ↥((univ \ w.1).powersetCard d) where
  toFun v := by
    have hvd : (v.1.1 \ w.1).card = d := v.2
    have hsplit := Finset.card_sdiff_add_card_inter v.1.1 w.1
    rw [v.1.2, hvd] at hsplit
    refine ⟨⟨v.1.1 ∩ w.1, Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, by omega⟩⟩,
      ⟨v.1.1 \ w.1, Finset.mem_powersetCard.mpr ⟨?_, hvd⟩⟩⟩
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
  invFun ab := by
    obtain ⟨ha, hac⟩ := Finset.mem_powersetCard.mp ab.1.2
    obtain ⟨hb, hbc⟩ := Finset.mem_powersetCard.mp ab.2.2
    refine ⟨⟨ab.1.1 ∪ ab.2.1, ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint (disjoint_of_parts ha hb), hac, hbc]
      omega
    · change ((ab.1.1 ∪ ab.2.1) \ w.1).card = d
      rw [union_sdiff_of_parts ha hb, hbc]
  left_inv v := by
    apply Subtype.ext
    apply Subtype.ext
    change (v.1.1 ∩ w.1) ∪ (v.1.1 \ w.1) = v.1.1
    rw [Finset.union_comm, Finset.sdiff_union_inter]
  right_inv ab := by
    obtain ⟨ha, _⟩ := Finset.mem_powersetCard.mp ab.1.2
    obtain ⟨hb, _⟩ := Finset.mem_powersetCard.mp ab.2.2
    apply Prod.ext
    · apply Subtype.ext
      exact union_inter_of_parts ha hb
    · apply Subtype.ext
      exact union_sdiff_of_parts ha hb

/-- The exact shell size is a product of the choices of removed and inserted symbols. -/
theorem shellCount_eq_choose (w : JohnsonVertex n k) (d : ℕ) (hd : d ≤ k) :
    shellCount w d = k.choose d * (n - k).choose d := by
  have hcompl : (univ \ w.1).card = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, w.2]
  unfold shellCount
  rw [Fintype.card_congr (shellEquiv w d hd), Fintype.card_prod]
  simp only [Fintype.card_coe, Finset.card_powersetCard, hcompl, w.2, Nat.choose_symm hd]

/-- A shell is nonempty whenever enough marked and unmarked symbols can be chosen. -/
theorem shellCount_pos (w : JohnsonVertex n k) (d : ℕ) (hd : d ≤ k) (hout : d ≤ n - k) :
    0 < shellCount w d := by
  rw [shellCount_eq_choose w d hd]
  exact Nat.mul_pos (Nat.choose_pos hd) (Nat.choose_pos hout)

noncomputable section

/-- The normalized uniform state supported on a distance shell. -/
def shellState (w : JohnsonVertex n k) (d : ℕ) (v : JohnsonVertex n k) : ℝ :=
  if exchangeDistance v w = d then (Real.sqrt (shellCount w d : ℝ))⁻¹ else 0

/-- The uniform state over the actual graph vertices. -/
def uniformState (n k : ℕ) (_v : JohnsonVertex n k) : ℝ :=
  (Real.sqrt (Fintype.card (JohnsonVertex n k) : ℝ))⁻¹

private theorem sum_shell_const (w : JohnsonVertex n k) (d : ℕ) (z : ℝ) :
    (∑ v : JohnsonVertex n k, if exchangeDistance v w = d then z else 0) =
      (shellCount w d : ℝ) * z := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  simp only [shellCount, Fintype.card_subtype]

/-- Distinct nonempty shells are orthogonal, and each has norm one. -/
theorem shellState_gram (w : JohnsonVertex n k) (d e : ℕ) (hd : 0 < shellCount w d) :
    shellState w d ⬝ᵥ shellState w e = if d = e then 1 else 0 := by
  classical
  unfold dotProduct
  by_cases hde : d = e
  · subst e
    rw [ite_eq_left (rfl : d = d)]
    have hterm (v : JohnsonVertex n k) :
        shellState w d v * shellState w d v =
          if exchangeDistance v w = d then (Real.sqrt (shellCount w d : ℝ))⁻¹ *
            (Real.sqrt (shellCount w d : ℝ))⁻¹ else 0 := by
      unfold shellState
      split_ifs <;> simp
    simp_rw [hterm]
    rw [sum_shell_const, ← mul_inv, Real.mul_self_sqrt (by positivity)]
    exact mul_inv_cancel₀ (by exact_mod_cast hd.ne')
  · rw [ite_eq_right hde]
    apply Finset.sum_eq_zero
    intro v _
    by_cases hv : exchangeDistance v w = d
    · simp [shellState, hv, hde]
    · simp [shellState, hv]

/-- The exact coefficient of a nonempty shell in the uniform input state. -/
theorem uniformState_shell_coefficient (w : JohnsonVertex n k) (d : ℕ)
    (hd : 0 < shellCount w d) :
    shellState w d ⬝ᵥ uniformState n k =
      Real.sqrt (shellCount w d : ℝ) / Real.sqrt (Fintype.card (JohnsonVertex n k) : ℝ) := by
  unfold dotProduct
  have hterm (v : JohnsonVertex n k) :
      shellState w d v * uniformState n k v =
        if exchangeDistance v w = d then (Real.sqrt (shellCount w d : ℝ))⁻¹ *
          (Real.sqrt (Fintype.card (JohnsonVertex n k) : ℝ))⁻¹ else 0 := by
    unfold shellState uniformState
    split_ifs <;> simp
  simp_rw [hterm]
  rw [sum_shell_const]
  have hpos : 0 < Real.sqrt (shellCount w d : ℝ) := by positivity
  have hcancel : (shellCount w d : ℝ) * (Real.sqrt (shellCount w d : ℝ))⁻¹ =
      Real.sqrt (shellCount w d : ℝ) := by
    calc
      _ = (Real.sqrt (shellCount w d : ℝ) * Real.sqrt (shellCount w d : ℝ)) *
          (Real.sqrt (shellCount w d : ℝ))⁻¹ := by rw [Real.mul_self_sqrt (by positivity)]
      _ = _ := by rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
  rw [div_eq_mul_inv, ← mul_assoc, hcancel]

/-- The four distance states of the tetrahedral graph in Section 2.1. -/
theorem tetrahedral_shell_basis {n : ℕ} (hn : 6 ≤ n) (w : JohnsonVertex n 3) (d e : Fin 4) :
    shellCount w d.val = (3 : ℕ).choose d.val * (n - 3).choose d.val ∧
      shellState w d.val ⬝ᵥ shellState w e.val = (if d = e then 1 else 0) ∧
      shellState w d.val ⬝ᵥ uniformState n 3 =
        Real.sqrt (shellCount w d.val : ℝ) / Real.sqrt (n.choose 3 : ℝ) := by
  have hd : d.val ≤ 3 := by have := d.isLt; omega
  have hpos := shellCount_pos w d.val hd (by omega)
  refine ⟨shellCount_eq_choose w d.val hd, ?_, ?_⟩
  · simpa [Fin.val_inj] using shellState_gram w d.val e.val hpos
  · rw [uniformState_shell_coefficient w d.val hpos, card_johnsonVertex]

end
end Qatlib.Papers.JohnsonWalk16.GraphSearch
