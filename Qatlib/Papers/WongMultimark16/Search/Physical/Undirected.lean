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
# Two classes when both endpoints of every marked bridge are marked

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


namespace Undirected

/-- The a,b order of Figure 7a, with constant red count in each row. -/
def data (m k : ℕ) : Diagram 1 2 where
  height := ![m+1]
  owner := ![0,0]
  width := ![k,m-k]
  mate := ![0,1]
  red := {0}

/-- Separate colored marked arcs from the unmarked complement. -/
def color (P : Finset (Label m)) (v : Vertex m) : Fin 2 :=
  if offset v ∈ P then 0 else 1

variable {P : Finset (Label m)}

/-- Exact per-row counts of the two color classes. -/
theorem row (h₀ : 0 ∉ P) (hk : P.card = k) (hm : k < m) (i : Label m) :
    Counts (fun j : Arm i => color P ⟨i,j⟩) ((data m k).line (common m i)) := by
  apply counts_of_sum
  intro g
  have he : ∀ v, g (color P v) = g 1 + (if offset v ∈ P then g 0-g 1 else 0) := by
    intro v
    by_cases h : offset v ∈ P <;> simp [color,h]
  simp only [he,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    arms,nsmul_eq_mul,sum_forward h₀,hk]
  simp [data,common,Diagram.line,Fin.sum_univ_succ,Nat.cast_sub hm.le]
  ring

/-- Each of the two classes is closed under the physical reversal. -/
theorem realize (hp : ∀ a, -a ∈ P ↔ a ∈ P) (h₀ : 0 ∉ P) (hc : P.card = k)
    (hk : 0 < k) (hm : k < m) :
    Realized (data m k) (common m) (color P) := by
  refine ⟨common_count m,row h₀ hc hm,fun _ => Subsingleton.elim _ _,?_,?_⟩
  · intro v
    by_cases h : offset v ∈ P <;> simp [color,h,reverse_offset,hp,data]
  intro c
  unfold Diagram.size
  apply Nat.mul_pos <;> fin_cases c <;> simp [data] <;> omega

/-- The red class consists of exactly the specified arcs. -/
theorem positions (P : Finset (Label m)) (k : ℕ) :
    (data m k).marks (color P) = byOffset P := by
  ext1 v
  rw [Diagram.accepted]
  by_cases h : offset v ∈ P <;> simp [byOffset,data,color,h]

/-- Full two-dimensional reduction for the actual Hamiltonian and measurement. -/
theorem dynamics (hp : ∀ a, -a ∈ P ↔ a ∈ P) (h₀ : 0 ∉ P) (hc : P.card = k)
    (hk : 0 < k) (hm : k < m) (L : List Pulse) :
    Module.finrank ℂ ((data m k).space (color P)) = 2 ∧
    chance (byOffset P) (run (generator (byOffset P)) L (start m)) =
      chance (data m k).red (run (data m k).reduced L ((data m k).input m)) := by
  rw [← positions P k]
  exact ⟨(realize hp h₀ hc hk hm).dimension,(realize hp h₀ hc hk hm).probability L⟩

end Undirected

end Qatlib.Papers.WongMultimark16.Search.Physical
