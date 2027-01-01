/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.Offsets
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Three classes when marked arcs and their reversals are disjoint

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


namespace Directed

/-- The a,b,c order of Figures 6a and 7b. -/
def data (m k : ℕ) : Diagram 1 3 where
  height := ![m+1]
  owner := ![0,0,0]
  width := ![k,m-2*k,k]
  mate := ![2,1,0]
  red := {0}

/-- Marked, unused and reverse-of-marked arcs. -/
def color (P : Finset (Label m)) (v : Vertex m) : Fin 3 :=
  if offset v ∈ P then 0 else if -offset v ∈ P then 2 else 1

/-- No two opposite offsets are simultaneously marked. -/
def Separated (P : Finset (Label m)) := ∀ a ∈ P, -a ∉ P

variable {P : Finset (Label m)}

/-- Forward and backward marked contributions occur at distinct endpoints. -/
theorem evaluate (hp : Separated P) (g : Fin 3 → ℂ) (v : Vertex m) :
    g (color P v) = g 1 + (if offset v ∈ P then g 0-g 1 else 0) +
      (if -offset v ∈ P then g 2-g 1 else 0) := by
  by_cases h : offset v ∈ P
  · simp [color,h,hp _ h]
  by_cases he : -offset v ∈ P <;> simp [color,h,he]

/-- Exact three-color multiplicity in each complete graph. -/
theorem row (hp : Separated P) (h₀ : 0 ∉ P) (hk : P.card = k) (hm : 2*k < m)
    (i : Label m) :
    Counts (fun j : Arm i => color P ⟨i,j⟩) ((data m k).line (common m i)) := by
  apply counts_of_sum
  intro g
  simp only [evaluate hp,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    arms,nsmul_eq_mul,sum_forward h₀,sum_reverse h₀,hk]
  simp [data,common,Diagram.line,Fin.sum_univ_succ,Nat.cast_sub hm.le]
  ring

/-- The physical reversal swaps red and yellow and fixes blue. -/
theorem realize (hp : Separated P) (h₀ : 0 ∉ P) (hc : P.card = k)
    (hk : 0 < k) (hm : 2*k < m) :
    Realized (data m k) (common m) (color P) := by
  refine ⟨common_count m,row hp h₀ hc hm,fun _ => Subsingleton.elim _ _,?_,?_⟩
  · intro v
    by_cases h : offset v ∈ P
    · simp [color,h,hp _ h,reverse_offset,data]
    by_cases he : -offset v ∈ P <;> simp [color,h,he,reverse_offset,data]
  intro c
  unfold Diagram.size
  apply Nat.mul_pos <;> fin_cases c <;> simp [data] <;> omega

/-- The marked positions are exactly the chosen offsets. -/
theorem positions (P : Finset (Label m)) (k : ℕ) :
    (data m k).marks (color P) = byOffset P := by
  ext1 v
  rw [Diagram.accepted]
  by_cases h : offset v ∈ P <;> by_cases he : -offset v ∈ P <;>
    simp [byOffset,data,color,h,he]

/-- Continuous-time evolution and the success event reduce to three colors. -/
theorem dynamics (hp : Separated P) (h₀ : 0 ∉ P) (hc : P.card = k)
    (hk : 0 < k) (hm : 2*k < m) (L : List Pulse) :
    Module.finrank ℂ ((data m k).space (color P)) = 3 ∧
    chance (byOffset P) (run (generator (byOffset P)) L (start m)) =
      chance (data m k).red (run (data m k).reduced L ((data m k).input m)) := by
  rw [← positions P k]
  exact ⟨(realize hp h₀ hc hk hm).dimension,(realize hp h₀ hc hk hm).probability L⟩

end Directed

end Qatlib.Papers.WongMultimark16.Search.Physical
