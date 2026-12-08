/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
public import Mathlib.GroupTheory.Goursat
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Coupled limits of two dense representations

[AharonovArad2011], Lemma 4.2 and §6.2, construct a quotient
isomorphism from simultaneous limits of a pair of representations. Take the
closure of the paired range, use compactness for surjective projections, and
apply Goursat's lemma. The graph of the quotient isomorphism is compact, so the
isomorphism is continuous. A separate diagonal estimate supplies the corrected
use of the two factors in Eq. (57).

The obstruction from unequal special unitary dimensions is a separate step.
-/

@[expose] public section

namespace Qatlib.Papers.BQPJonesPoly06.MainResults

section

open Filter
open scoped Topology

set_option autoImplicit false


/-- Independent approximation in the two factors is preserved under diagonal
selection when the first-factor targets converge. -/
theorem two_factor_diagonal {G A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    (a : G → A) (b : G → B) (u : ℕ → A) (U : A) (V : B)
    (hu : Tendsto u atTop (𝓝 U))
    (rows : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ s : G, dist (a s) (u k) < ε ∧ dist (b s) V < ε) :
    ∃ word : ℕ → G, Tendsto (fun n => a (word n)) atTop (𝓝 U) ∧
      Tendsto (fun n => b (word n)) atTop (𝓝 V) := by
  classical
  have choices (n : ℕ) := rows n (1 / ((n : ℝ) + 1)) (by positivity)
  choose word ha hb using choices
  have hsmall : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have radius (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ n ≥ N, 1 / ((n : ℝ) + 1) < ε := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hsmall ε hε
    refine ⟨N, fun n hn => ?_⟩
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ 1 / ((n : ℝ) + 1) by positivity)]
      using hN n hn
  refine ⟨word, Metric.tendsto_atTop.2 ?_, Metric.tendsto_atTop.2 ?_⟩
  · intro ε hε
    obtain ⟨N, hN⟩ := radius (ε / 2) (half_pos hε)
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hu (ε / 2) (half_pos hε)
    refine ⟨max N M, fun n hn => ?_⟩
    have h₁ := hN n ((le_max_left N M).trans hn)
    have h₂ := hM n ((le_max_right N M).trans hn)
    exact (dist_triangle (a (word n)) (u n) U).trans_lt (by linarith [ha n])
  · intro ε hε
    obtain ⟨N, hN⟩ := radius ε hε
    exact ⟨N, fun n hn => (hb n).trans (hN n hn)⟩

/-- Approximating two different centers in the same metric factor forces a
sum-of-errors lower bound and cannot give arbitrarily small errors at both. -/
theorem repeated_factor_error {A : Type*} [PseudoMetricSpace A]
    (a U V : A) {ε : ℝ} (hU : dist a U < ε) (hV : dist a V < ε) :
    dist U V < 2 * ε := by
  have h := dist_triangle U a V
  rw [dist_comm U a] at h
  linarith

end

section

open Function Set

set_option autoImplicit false


variable {G A B : Type*} [Group G] [Group A] [Group B]
  [TopologicalSpace A] [IsTopologicalGroup A]
  [TopologicalSpace B] [IsTopologicalGroup B]

/-- The subgroup of attainable simultaneous limits under the two representations. -/
def jointClosure (a : G →* A) (b : G →* B) : Subgroup (A × B) :=
  (a.prod b).range.topologicalClosure

/-- Compactness of the second factor ensures the closed attainable subgroup
projects onto the first factor when that representation has dense range. -/
theorem joint_fst_surjective [CompactSpace B] (a : G →* A) (b : G →* B)
    (ha : DenseRange a) :
    Surjective (Prod.fst ∘ (jointClosure a b).subtype) := by
  let H := jointClosure a b
  let P := (Prod.fst : A × B → A) '' (H : Set (A × B))
  have hH : IsClosed (H : Set (A × B)) := Subgroup.isClosed_topologicalClosure _
  have hP : IsClosed P := isClosedMap_fst_of_compactSpace _ hH
  have hrange : Set.range a ⊆ P := by
    rintro _ ⟨g, rfl⟩
    exact ⟨(a g, b g), (Subgroup.le_topologicalClosure _) ⟨g, rfl⟩, rfl⟩
  have hall : Set.univ ⊆ P := by
    rw [← ha.closure_range]
    exact closure_minimal hrange hP
  intro x
  obtain ⟨pair, hp, heq⟩ := hall (Set.mem_univ x)
  exact ⟨⟨pair, hp⟩, heq⟩

/-- Compactness of the first factor ensures the closed attainable subgroup
projects onto the second factor when that representation has dense range. -/
theorem joint_snd_surjective [CompactSpace A] (a : G →* A) (b : G →* B)
    (hb : DenseRange b) :
    Surjective (Prod.snd ∘ (jointClosure a b).subtype) := by
  let H := jointClosure a b
  let P := (Prod.snd : A × B → B) '' (H : Set (A × B))
  have hH : IsClosed (H : Set (A × B)) := Subgroup.isClosed_topologicalClosure _
  have hP : IsClosed P := isClosedMap_snd_of_compactSpace _ hH
  have hrange : Set.range b ⊆ P := by
    rintro _ ⟨g, rfl⟩
    exact ⟨(a g, b g), (Subgroup.le_topologicalClosure _) ⟨g, rfl⟩, rfl⟩
  have hall : Set.univ ⊆ P := by
    rw [← hb.closure_range]
    exact closure_minimal hrange hP
  intro y
  obtain ⟨pair, hp, heq⟩ := hall (Set.mem_univ y)
  exact ⟨⟨pair, hp⟩, heq⟩

/-- For a pair of dense compact-group representations, the vertical and
horizontal identity slices are closed normal subgroups, and the corresponding
quotients are related by the continuous isomorphism induced by simultaneous limits. -/
theorem closed_normal_quotients [CompactSpace A] [CompactSpace B]
    (a : G →* A) (b : G →* B) (ha : DenseRange a) (hb : DenseRange b) :
    ∃ (L : Subgroup A) (R : Subgroup B) (_ : L.Normal) (_ : R.Normal),
      IsClosed (L : Set A) ∧ IsClosed (R : Set B) ∧
      (∀ x : A, x ∈ L ↔ (x, 1) ∈ jointClosure a b) ∧
      (∀ y : B, y ∈ R ↔ (1, y) ∈ jointClosure a b) ∧
      ∃ e : A ⧸ L ≃* B ⧸ R, Continuous e := by
  let H := jointClosure a b
  have hH : IsClosed (H : Set (A × B)) := Subgroup.isClosed_topologicalClosure _
  have h₁ := joint_fst_surjective a b ha
  have h₂ := joint_snd_surjective a b hb
  have hL : IsClosed (H.goursatFst : Set A) := by
    convert hH.preimage (continuous_id.prodMk (continuous_const : Continuous (fun _ : A => (1 : B)))) using 1
    ext x
    exact Subgroup.mem_goursatFst
  have hR : IsClosed (H.goursatSnd : Set B) := by
    convert hH.preimage ((continuous_const : Continuous (fun _ : B => (1 : A))).prodMk continuous_id) using 1
    ext y
    exact Subgroup.mem_goursatSnd
  let _ : H.goursatFst.Normal := Subgroup.normal_goursatFst h₁
  let _ : H.goursatSnd.Normal := Subgroup.normal_goursatSnd h₂
  let _ : IsClosed (H.goursatFst : Set A) := hL
  let _ : IsClosed (H.goursatSnd : Set B) := hR
  let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let q : H →* (A ⧸ H.goursatFst) × (B ⧸ H.goursatSnd) :=
    (((QuotientGroup.mk' H.goursatFst).prodMap (QuotientGroup.mk' H.goursatSnd))).comp H.subtype
  have hq : Continuous q :=
    (QuotientGroup.continuous_mk.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (QuotientGroup.continuous_mk.comp (continuous_snd.comp continuous_subtype_val))
  obtain ⟨e, he⟩ := Subgroup.goursat_surjective h₁ h₂
  have hClosed : IsClosed (e.toMonoidHom.graph :
      Set ((A ⧸ H.goursatFst) × (B ⧸ H.goursatSnd))) := by
    rw [← he]
    exact (isCompact_range hq).isClosed
  have hGraph : IsClosed (Function.graph e) := by
    convert hClosed using 1
    ext p
    simp [Function.graph, eq_comm]
  exact ⟨H.goursatFst, H.goursatSnd, inferInstance, inferInstance, hL, hR,
    fun _ => Subgroup.mem_goursatFst, fun _ => Subgroup.mem_goursatSnd,
    e, continuous_of_isClosed_graph hGraph⟩

end

end Qatlib.Papers.BQPJonesPoly06.MainResults
