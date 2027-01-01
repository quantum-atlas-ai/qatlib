/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.IsolatedLevel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two low levels separated from the rest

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
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

/-- Closeness to the isolated basis eigenline given the residual
of a nearby trial vector. -/
theorem isolated_ray (hh : H.IsHermitian) (i : V) (hb : 0 < b)
    (hd : ∀ j, j ≠ i → b ≤ |hh.eigenvalues j-a|)
    (hs : ‖s‖ = 1) (hx : ‖x-s‖ ≤ ε) (hr : ‖op (shifted H a) x‖ ≤ η) :
    ∃ q : ℂ, ‖q‖ = 1 ∧
      ‖s - q • hh.eigenvectorBasis i‖ ≤ 2*(ε+η/b) := by
  have he : ‖x - ⟪hh.eigenvectorBasis i,x⟫_ℂ • hh.eigenvectorBasis i‖ ≤ η/b := by
    rw [le_div_iff₀ hb,mul_comm]
    exact (resolved_distance hh i hb.le hd x).trans hr
  apply normalize_phase hs (hh.eigenvectorBasis.orthonormal.norm_eq_one i) (q := ⟪hh.eigenvectorBasis i,x⟫_ℂ)
  refine (norm_sub_le_norm_sub_add_norm_sub _ x _).trans (add_le_add ?_ he)
  rwa [norm_sub_rev]

omit [DecidableEq V] in
/-- When the low band contains at most two levels, any two distinct
indices within it exhaust that band, including multiplicity. -/
theorem exhaust_pair (E : V → ℝ)
    (hc : (Finset.univ.filter (fun i => E i ≤ 1/8)).card ≤ 2)
    {i j : V} (hi : E i ≤ 1/8) (hj : E j ≤ 1/8) (hn : i ≠ j) :
    ∀ k, k ≠ i → k ≠ j → 1/8 < E k := by
  classical
  intro k hk hl
  by_contra! he
  have hu : ({k,i,j} : Finset V) ⊆ Finset.univ.filter (fun i => E i ≤ 1/8) := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases hv with rfl|rfl|rfl <;> assumption
  have h₃ := (Finset.card_le_card hu).trans hc
  simp [hk,hl,hn] at h₃

/-- Spectral information which fixes the order of the two eigenvalues,
compares with the two signed target values and rules out intruders. -/
def SplitAt (E : V → ℝ) (i j : V) (a η : ℝ) :=
  i ≠ j ∧ E i < E j ∧ |E i - (-a)| ≤ 2*η ∧ |E j-a| ≤ 2*η ∧
    ∀ k, k ≠ i → k ≠ j → 1/8 < E k

omit [DecidableEq V] in
/-- The two signed residual tests see different levels and account for
the entire low band. -/
theorem split_at (E : V → ℝ)
    (hc : (Finset.univ.filter (fun i => E i ≤ 1/8)).card ≤ 2)
    {i j : V} (hi : |E i - (-a)| ≤ 2*η) (hj : |E j-a| ≤ 2*η)
    (ha : 0 < a) (hu : a ≤ 1/16) (he : 2*η ≤ a/2) :
    SplitAt E i j a η := by
  have hl := (abs_le.mp hi).2
  obtain ⟨hr,ht⟩ := abs_le.mp hj
  have hv : E i < E j := by linarith
  have hn : i ≠ j := fun hij => hv.ne (congrArg E hij)
  exact ⟨hn,hv,hi,hj,exhaust_pair E hc (by linarith) (by linarith) hn⟩

omit [Fintype V] [DecidableEq V] in
/-- Both trial energies are at distance at least a from every level
other than their assigned partner. -/
theorem SplitAt.others {E : V → ℝ} {i j : V} (h : SplitAt E i j a η)
    (ha : 0 < a) (hu : a ≤ 1/16) (he : 2*η ≤ a/2) :
    (∀ k, k ≠ i → a ≤ |E k - (-a)|) ∧ (∀ k, k ≠ j → a ≤ |E k-a|) := by
  rcases h with ⟨_,_,hi,hj,hh⟩
  constructor
  · intro k hk
    apply le_trans _ (le_abs_self _)
    by_cases hv : k = j
    · subst k
      linarith [(abs_le.mp hj).1]
    linarith [hh k hk hv]
  intro k hk
  by_cases hv : k = i
  · subst k
    exact le_trans (by linarith [(abs_le.mp hi).2]) (neg_le_abs _)
  exact le_trans (by linarith [hh k hv hk]) (le_abs_self _)

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
