/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.Walk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Vertex and edge cuts read from a symmetric adjacency matrix

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

/-- Nontrivial cut on the vertices remaining after deleting D. -/
def splitOff (D : Finset ι) (c : ι → Bool) :=
  ∃ u v, u ∉ D ∧ v ∉ D ∧ c u = false ∧ c v = true

/-- No undeleted edge crosses the cut. -/
def flatOff (A : Matrix ι ι ℂ) (D : Finset ι) (c : ι → Bool) :=
  ∀ u v, u ∉ D → v ∉ D → A u v ≠ 0 → c u = c v

/-- Connectivity after every deletion of fewer than k vertices. -/
def survives (A : Matrix ι ι ℂ) (k : ℕ) :=
  ∀ D : Finset ι, D.card < k → ∀ c : ι → Bool, flatOff A D c → ¬ splitOff D c

/-- Minimum number of deleted vertices leaving a disconnected graph.
Our applications all admit a deletion leaving at least two survivors. -/
def vertexConnectivity (A : Matrix ι ι ℂ) (k : ℕ) :=
  IsLeast {n : ℕ | ∃ (D : Finset ι) (c : ι → Bool),
    D.card = n ∧ flatOff A D c ∧ splitOff D c} k

/-- Crossing edges counted once, from the false side to the true side. -/
def crossing (A : Matrix ι ι ℂ) (c : ι → Bool) :=
  Finset.univ.filter (fun e : ι × ι =>
    c e.1 = false ∧ c e.2 = true ∧ A e.1 e.2 ≠ 0)

/-- The minimum edge cut over all nontrivial bipartitions. -/
def edgeConnectivity (A : Matrix ι ι ℂ) (k : ℕ) :=
  IsLeast {n : ℕ | ∃ c : ι → Bool, splitOff ∅ c ∧ (crossing A c).card = n} k

variable {D : Finset ι} {c : ι → Bool} {u v : ι}

omit [Fintype ι] [DecidableEq ι] in
/-- An explicit deletion and a matching lower bound certify the vertex cut. -/
theorem vertex_cut (hs : survives A k) (hd : D.card = k) (hf : flatOff A D c)
    (hc : splitOff D c) : vertexConnectivity A k := by
  refine ⟨⟨D,c,hd,hf,hc⟩,?_⟩
  rintro n ⟨E,b,rfl,he,hb⟩
  exact le_of_not_gt fun lt => hs E lt b he hb

omit [DecidableEq ι] in
/-- Characterization of an oriented crossing edge. -/
theorem crosses : (u,v) ∈ crossing A c ↔ c u = false ∧ c v = true ∧ A u v ≠ 0 := by
  simp [crossing]

/-- All endpoints on one chosen side of the cut. -/
def ends (A : Matrix ι ι ℂ) (c : ι → Bool) (p : Bool) :=
  (crossing A c).image (fun e => if p then e.2 else e.1)

/-- Endpoint removal really uses only the designated side. -/
theorem ends_color {p : Bool} (h : u ∈ ends A c p) : c u = p := by
  obtain ⟨⟨s,t⟩,he,rfl⟩ := Finset.mem_image.mp h
  cases p
  · exact (crosses.mp he).1
  · exact (crosses.mp he).2.1

/-- Removing the endpoints on either side eliminates all crossing edges. -/
theorem ends_flat (hs : ∀ u v, A u v ≠ 0 → A v u ≠ 0) (c : ι → Bool) (p : Bool) :
    flatOff A (ends A c p) c := by
  intro u v hu hv he
  have h : ∀ x y, x ∉ ends A c p → y ∉ ends A c p →
      c x = false → c y = true → A x y ≠ 0 → False := by
    intro x y hx hy h0 h1 ha
    have hm : (x,y) ∈ crossing A c := crosses.mpr ⟨h0,h1,ha⟩
    cases p
    · exact hx (Finset.mem_image.mpr ⟨(x,y),hm,rfl⟩)
    · exact hy (Finset.mem_image.mpr ⟨(x,y),hm,rfl⟩)
  cases hx : c u <;> cases hy : c v
  · rfl
  · exact (h u v hu hv hx hy he).elim
  · exact (h v u hv hu hy hx (hs u v he)).elim
  · rfl

end Qatlib.Papers.Connectivity14.MainResults.Physical
