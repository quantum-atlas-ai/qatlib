/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Cubic.Collect
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Equation (32) with the four-vertex case retained

The affine identity applies to any function of the common-neighbor
count. It reduces to the printed formula on a connected cubic graph
of size other than four.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Cubic

open SimpleGraph
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (hd : G.IsRegularOfDegree 3)
/-- Every four-clique, considered as an unordered set, occurs in the
enumeration of K. No choice of a diagonal affects its multiplicity. -/
theorem complete_count (G : SimpleGraph V) :
    K G = (Finset.univ.filter fun s : Finset V => s.card = 4 ∧ complete G s).card := by
  unfold K
  congr 1
  ext s
  simp only [Finset.mem_filter,mem_pieces,Finset.mem_univ,true_and]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩ := Finset.card_eq_four.mp h.1
  have hc := h.2
  exact Or.inr ⟨a,b,c,d,
    ⟨hc a (by simp) b (by simp) hab,hc a (by simp) c (by simp) hac,hc b (by simp) c (by simp) hbc⟩,
    ⟨hc a (by simp) b (by simp) hab,hc a (by simp) d (by simp) had,hc b (by simp) d (by simp) hbd⟩,
    hcd,rfl⟩

include hd

omit [Fintype V] in
/-- A complete four-site set has no outgoing edges in a cubic graph. -/
theorem complete_closed {s : Finset V} (h4 : s.card = 4) (hs : complete G s)
    {a b : V} (ha : a ∈ s) (hab : G.Adj a b) : b ∈ s := by
  have he : s.erase a = G.neighborFinset a := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨hn,hx⟩ := Finset.mem_erase.mp hx
      exact (mem_neighborFinset _ _ _).mpr (hs a ha x hx hn.symm)
    · rw [Finset.card_erase_of_mem ha,h4,card_neighborFinset_eq_degree,hd]
  have hm := (G.mem_neighborFinset a b).mpr hab
  rw [← he] at hm
  exact (Finset.mem_erase.mp hm).2

/-- On the connected inputs of Section V the only graph containing
a complete four-site component is that component itself. -/
theorem no_complete (hc : G.Connected) (hn : Fintype.card V ≠ 4) : K G = 0 := by
  unfold K
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro s hs
  obtain ⟨_,h4,hh⟩ := Finset.mem_filter.mp hs
  have reach (a b : V) (w : G.Walk a b) : a ∈ s → b ∈ s := by
    induction w with
    | nil => exact id
    | cons he _ ih => exact fun ha => ih (complete_closed hd h4 hh ha he)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have hun : s = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro b
    obtain ⟨w⟩ := hc a b
    exact reach a b w ha
  rw [hun,Finset.card_univ] at h4
  exact hn h4

variable [Fintype G.edgeSet]

omit [DecidableEq V] in
/-- Number of clauses as a real coefficient in the objective. -/
theorem edge_number_real : (G.edgeFinset.card:ℝ) = 3 * Fintype.card V / 2 := by
  have he : 2 * (G.edgeFinset.card:ℝ) = 3 * Fintype.card V := by
    exact_mod_cast edge_number hd
  linarith

/-- Aggregate any real edge observable determined by the number of
common neighbors. The complete components contribute six g4 edges each. -/
theorem sum_types (F : Sym2 V → ℝ) (f : ℕ → ℝ)
    (hf : ∀ e ∈ G.edgeFinset, F e = f (commonCount G e)) :
    ∑ e ∈ G.edgeFinset, F e =
      ((S G:ℝ) + 6*K G) * f 2 +
      (4*(S G:ℝ) + 3*T G) * f 1 +
      (3*(Fintype.card V:ℝ)/2 - 5*S G - 3*T G - 6*K G) * f 0 := by
  have hh := sum_zero hd (fun n => f n - f 0) (sub_self _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, edge_number_real hd] at hh
  simp only [nsmul_eq_mul] at hh
  rw [Finset.sum_congr rfl hf]
  linarith only [hh]

/-- The remaining edges in Eq. (32), with natural subtraction and
the six-edge correction for each complete component. -/
theorem six_count_exact :
    (G.edgeFinset.filter fun e => commonCount G e = 0).card =
      3 * Fintype.card V / 2 - 5*S G - 3*T G - 6*K G := by
  have hc := six_count hd
  have he := edge_number hd
  omega

/-- Eq. (32) also holds without connectivity provided that there
is no complete four-vertex component. -/
theorem equation32_of_no_complete (hk : K G = 0)
    (F : Sym2 V → ℝ) (f : ℕ → ℝ)
    (hf : ∀ e ∈ G.edgeFinset, F e = f (commonCount G e)) :
    ∑ e ∈ G.edgeFinset, F e =
      (S G:ℝ) * f 2 + (4*(S G:ℝ) + 3*T G) * f 1 +
      (3*(Fintype.card V:ℝ)/2 - 5*S G - 3*T G) * f 0 := by
  simpa only [hk,Nat.cast_zero,mul_zero,add_zero,sub_zero] using sum_types hd F f hf

/-- Eq. (32) under the stated connected, nonexceptional hypotheses.
The function values at 2, 1 and 0 are the g4, g5 and g6 terms. -/
theorem equation32 (hc : G.Connected) (hn : Fintype.card V ≠ 4)
    (F : Sym2 V → ℝ) (f : ℕ → ℝ)
    (hf : ∀ e ∈ G.edgeFinset, F e = f (commonCount G e)) :
    ∑ e ∈ G.edgeFinset, F e =
      (S G:ℝ) * f 2 + (4*(S G:ℝ) + 3*T G) * f 1 +
      (3*(Fintype.card V:ℝ)/2 - 5*S G - 3*T G) * f 0 :=
  equation32_of_no_complete hd (no_complete hd hc hn) F f hf

end Qatlib.Papers.QAOAOrig14.MainResults.Cubic
