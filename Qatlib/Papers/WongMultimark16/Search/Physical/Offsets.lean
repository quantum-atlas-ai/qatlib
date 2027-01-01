/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.PairChart
public import Qatlib.Papers.WongMultimark16.Search.Physical.LastWindow
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A cyclic row arrangement with arbitrary nonzero offsets

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m n s d k : ℕ} {i : Label m} {u v : Vertex m} {γ : ℝ}


/-- One clique type, since the same pattern is translated through every row. -/
def common (m : ℕ) (_ : Label m) : Fin 1 := 0

/-- Every clique belongs to this unique type. -/
theorem common_count (m : ℕ) : Counts (common m) ![m+1] := by
  intro c
  have he : c = 0 := Subsingleton.elim _ _
  simp [he,common,Label]

/-- Difference of the two clique labels in the cyclic group of order M+1. -/
def offset (v : Vertex m) := v.2.val-v.1

/-- Bridge reversal negates the offset. -/
theorem reverse_offset (v : Vertex m) : offset (Simplex.flip v) = -offset v := by
  simp [offset,Simplex.flip]

/-- Mark the same set of differences in every clique. -/
def byOffset (P : Finset (Label m)) := Finset.univ.filter (fun v => offset v ∈ P)

/-- Nonzero differences occur once per row in either orientation. -/
theorem sum_offsets {P : Finset (Label m)} (h₀ : 0 ∉ P) (i : Label m)
    (e : Equiv.Perm (Label m)) (he : e i = 0) (x : ℂ) :
    (∑ j : Arm i, if e j.val ∈ P then x else 0) = (P.card:ℂ)*x := by
  let g := fun j => if j ∈ P then x else (0:ℂ)
  have ha := others (fun j => g (e j)) i
  rw [Equiv.sum_comp e g,he] at ha
  simpa [g,h₀,← Finset.sum_filter] using ha

/-- Count vertices with a selected forward difference. -/
theorem sum_forward {P : Finset (Label m)} (h₀ : 0 ∉ P) (i : Label m) (x : ℂ) :
    (∑ j : Arm i, if offset (⟨i,j⟩ : Vertex m) ∈ P then x else 0) = (P.card:ℂ)*x :=
  sum_offsets h₀ i (Equiv.subRight i) (sub_self i) x

/-- Count vertices with the reverse of a selected difference. -/
theorem sum_reverse {P : Finset (Label m)} (h₀ : 0 ∉ P) (i : Label m) (x : ℂ) :
    (∑ j : Arm i, if -offset (⟨i,j⟩ : Vertex m) ∈ P then x else 0) = (P.card:ℂ)*x := by
  simpa only [offset,neg_sub,Equiv.subLeft_apply] using
    sum_offsets h₀ i (Equiv.subLeft i) (sub_self i) x

/-- The equal per-clique count required for the final walk is exact. -/
theorem offset_layout {P : Finset (Label m)} (h₀ : 0 ∉ P) (hk : P.card = k) :
    Layout Finset.univ (byOffset P) k := by
  intro i
  have hc : ((Finset.univ.filter (fun j : Arm i =>
      offset (⟨i,j⟩ : Vertex m) ∈ P)).card:ℂ) = k := by
    simpa [hk] using sum_forward h₀ i 1
  simp only [Finset.mem_univ,ite_true,byOffset,Finset.mem_filter,true_and]
  exact_mod_cast hc

end Qatlib.Papers.WongMultimark16.Search.Physical
