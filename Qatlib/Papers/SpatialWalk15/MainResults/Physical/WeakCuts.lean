/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.CutTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Union over all locations and all cut sizes

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Boundary
open Regular Forest

variable {V : Type} [Fintype V] [DecidableEq V] {G A : SimpleGraph V} {S T U : Finset V}
variable {i u v w x y : V} {k r n m j s l t L : ℕ} {a b c d h p q ε δ : ℝ}
variable {x₀ Z : ℝ} {N : ℕ → ℝ}


/-- A set of at most half of the labels with exceptionally few
edges leaving it. -/
def weak (G : SimpleGraph V) (S : Finset V) :=
  0 < S.card ∧ 2*S.card ≤ Fintype.card V ∧ 10000*cut G S ≤ S.card

/-- Samples at a specified set S and crossing count j. -/
def badAt (k : ℕ) (S : Finset V) (j : ℕ) :=
  (stratum k S j).filter (fun G => weak G S)

/-- Bound applies even for small, empty, or oversized sets. -/
theorem bad_count (hk : 3 ≤ k) (hn : 200*k^2 ≤ Fintype.card V) (S : Finset V) (j : ℕ) :
    (Fintype.card V:ℝ) * ((Fintype.card V).choose S.card:ℝ) * (badAt k S j).card ≤
      (family V k).card * price S.card := by
  by_cases h : (badAt k S j).Nonempty
  · obtain ⟨G,hG⟩ := h
    obtain ⟨hh,hp,hl,hj⟩ := Finset.mem_filter.mp hG
    obtain ⟨hg,he⟩ := in_stratum.mp hh
    have hs : 3 ≤ S.card := by
      by_contra! hu
      have hm := tiny hg hk hp (by omega)
      omega
    refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show
      (badAt k S j).card ≤ (stratum k S j).card from Finset.card_filter_le _ _))
        (by positivity)) ?_
    exact count_one S ⟨hk,hp,hl,hn⟩ hs (by omega)
  rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty,Nat.cast_zero,mul_zero]
  exact mul_nonneg (by positivity) (price_nonneg _)

/-- Union over all subsets of the same size. -/
def atSize (V : Type) [Fintype V] [DecidableEq V] (k s j : ℕ) :=
  (Finset.univ.powersetCard s).biUnion (fun S : Finset V => badAt k S j)

/-- The combinatorial multiplicity of equal-size sets cancels the
binomial factor in the one-cut estimate. -/
theorem size_bound (hk : 3 ≤ k) (hn : 200*k^2 ≤ Fintype.card V)
    (s j : ℕ) :
    (Fintype.card V:ℝ) * (atSize V k s j).card ≤ (family V k).card * price s := by
  let A := (Finset.univ : Finset V).powersetCard s
  have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) (family V k).card) (price_nonneg s)
  by_cases ha : A.Nonempty
  · have hc : A.card = (Fintype.card V).choose s := by
      rw [Finset.card_powersetCard,Finset.card_univ]
    have he (S : Finset V) (hS : S ∈ A) :
        (Fintype.card V:ℝ)*A.card*(badAt k S j).card ≤ (family V k).card*price s := by
      have hu := bad_count hk hn S j
      rw [(Finset.mem_powersetCard.mp hS).2,← hc] at hu
      exact hu
    have ht := Finset.sum_le_sum he
    rw [← Finset.mul_sum,← Nat.cast_sum,Finset.sum_const,nsmul_eq_mul,mul_comm
      (Fintype.card V:ℝ),mul_assoc] at ht
    have hh := le_of_mul_le_mul_left ht (by exact_mod_cast Finset.card_pos.mpr ha)
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr Finset.card_biUnion_le)
      (Nat.cast_nonneg _)).trans hh
  unfold atSize
  have he : Finset.powersetCard s (Finset.univ : Finset V) = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp ha
  simpa [he] using hp

/-- All defective graphs witnessed by a set of size s. -/
def layerBad (V : Type) [Fintype V] [DecidableEq V] (k s : ℕ) :=
  (Finset.range (s+1)).biUnion (atSize V k s)

/-- Summation over the possible crossing counts. -/
theorem layer_bound (hk : 3 ≤ k) (hn : 200*k^2 ≤ Fintype.card V) (s : ℕ) :
    (Fintype.card V:ℝ) * (layerBad V k s).card ≤ (family V k).card * charge s := by
  have ht := Finset.sum_le_sum (s := Finset.range (s+1)) fun j _ => size_bound hk hn s j
  rw [← Finset.mul_sum,← Nat.cast_sum,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul] at ht
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr Finset.card_biUnion_le)
    (Nat.cast_nonneg _)).trans (ht.trans_eq ?_)
  unfold charge
  ring

end Boundary

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
