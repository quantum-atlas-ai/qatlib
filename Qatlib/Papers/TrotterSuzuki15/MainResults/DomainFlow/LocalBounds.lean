/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Compression
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Relative Baire bounds and compact intervals of locally bounded times
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


/-- Points at which a scalar function admits some local upper bound. -/
def limited (f : ℝ → ℝ) : Set ℝ := ⋃ n : ℕ, interior {x | f x ≤ n}

/-- These points form an open set. -/
theorem limited_open (f : ℝ → ℝ) : IsOpen (limited f) :=
  isOpen_iUnion fun _ => isOpen_interior

/-- A local upper bound supplies membership in the open set. -/
theorem limited_of_eventually {f : ℝ → ℝ} {x C : ℝ} (h : ∀ᶠ z in 𝓝 x, f z ≤ C) :
    x ∈ limited f := by
  obtain ⟨n,hn⟩ := exists_nat_gt C
  refine mem_iUnion.mpr ⟨n,mem_interior_iff_mem_nhds.mpr ?_⟩
  exact h.mono fun _ hz => hz.trans hn.le

/-- On any compact subset of the locally bounded points the
individual bounds can be made uniform. -/
theorem compact_bound {f : ℝ → ℝ} {K : Set ℝ} (hk : IsCompact K) (h : K ⊆ limited f) :
    BddAbove (f '' K) := by
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover (fun n : ℕ => interior {x | f x ≤ n})
    (fun _ => isOpen_interior) h
  refine ⟨(s.sup id : ℕ),?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨n,hn,hm⟩ := mem_iUnion₂.mp (hs hx)
  have hle : n ≤ s.sup id := Finset.le_sup (f := id) hn
  have hm' := interior_subset hm
  exact (show f x ≤ n from hm').trans (by exact_mod_cast hle)

/-- Within every nonempty closed subset, the closed-sublevel
hypothesis gives a relatively open piece with a common bound. -/
theorem relative_bound {f : ℝ → ℝ} (hc : ∀ n : ℕ, IsClosed {x | f x ≤ n})
    {K : Set ℝ} (hk : IsClosed K) (hn : K.Nonempty) :
    ∃ x ∈ K, ∃ r : ℝ, 0 < r ∧ ∃ n : ℕ, ∀ y ∈ K, dist y x < r → f y ≤ n := by
  let : CompleteSpace K := hk.completeSpace_coe
  let : Nonempty K := hn.to_subtype
  let U := fun n : ℕ => {z : K | f z ≤ n}
  have hU (n : ℕ) : IsClosed (U n) := (hc n).preimage continuous_subtype_val
  have hh : ⋃ n : ℕ, U n = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨n,he⟩ := exists_nat_gt (f y)
    exact mem_iUnion.mpr ⟨n,he.le⟩
  obtain ⟨n,x,hx⟩ := nonempty_interior_of_iUnion_of_closed hU hh
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  exact ⟨x,x.property,r,hr,n,fun y hy hxy => he (show (⟨y,hy⟩ : K) ∈ Metric.ball x r from hxy)⟩

/-- Real intervals do not increase distance from either endpoint. -/
theorem interval_dist {x y z : ℝ} (hz : z ∈ uIcc x y) : dist x z ≤ dist x y := by
  rw [Real.dist_eq,Real.dist_eq]
  rcases mem_uIcc.mp hz with h|h
  · rw [abs_of_nonpos (by linarith : x-z ≤ 0),abs_of_nonpos (by linarith : x-y ≤ 0)]
    linarith
  rw [abs_of_nonneg (by linarith : 0 ≤ x-z),abs_of_nonneg (by linarith : 0 ≤ x-y)]
  linarith

/-- The only point of the segment at the far endpoint's distance
is the far endpoint itself. -/
theorem interval_strict {x y z : ℝ} (hz : z ∈ uIcc x y) (hne : z ≠ y) :
    dist x z < dist x y := by
  rw [Real.dist_eq,Real.dist_eq]
  rcases mem_uIcc.mp hz with h|h
  · have hl := lt_of_le_of_ne h.2 hne
    rw [abs_of_nonpos (by linarith : x-z ≤ 0),abs_of_nonpos (by linarith : x-y ≤ 0)]
    linarith
  have hl := lt_of_le_of_ne h.1 (Ne.symm hne)
  rw [abs_of_nonneg (by linarith : 0 ≤ x-z),abs_of_nonneg (by linarith : 0 ≤ x-y)]
  linarith

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
