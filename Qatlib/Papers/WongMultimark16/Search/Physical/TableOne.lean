/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.LargeCells
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The intermediate and terminal transfers in the color basis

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
variable {p q : ℕ} {F G B : Finset (Vertex m)} {a b β : ℝ}


/-- A row of Table 1. There are p active cliques with k marked vertices
each. A blue row has M−q vertices, and the bulk is the ordered pairs
of the other M−q labels. -/
def TableOne (p k q : ℕ) (F G B : Finset (Vertex m)) :=
  q+2 ≤ m ∧ 0 < p ∧ 0 < k ∧ G.card = (m-q)*(m-q-1) ∧ B.card = p*(m-q) ∧
  ∃ R, R.card = p ∧ Layout R F k ∧ B ⊆ rows R

/-- The normalized color-state error at a given physical time. -/
def leg (F : Finset (Vertex m)) (a t : ℝ) (x y : Vec m) :=
  ‖walk (generator F a) t x - turn m a t • y‖

/-- Explicit comparison of the two named classes against the initial
and active-row uniform states. -/
theorem TableOne.endpoints (ht : TableOne p k q F G B) :
    ‖start m - uniform G‖ ≤ 2*(ρ m * Real.sqrt (2*((q:ℝ)+1))) ∧
    ∃ R, R.card = p ∧ Layout R F k ∧
      ‖uniform (rows R) - uniform B‖ ≤ 2*(ρ m * Real.sqrt q) := by
  obtain ⟨hm,hp,_,hg,hb,R,rfl,hr,hs⟩ := ht
  refine ⟨bulk_distance hm hg,R,rfl,hr,active_distance hp hs ?_ ?_⟩
  · rw [hb]
    exact Nat.mul_pos hp (by omega)
  rw [rows_card,hb,Nat.mul_sub]
  omega

/-- Finite bounds for the three physical transfers in the table. -/
theorem TableOne.transfers (ht : TableOne p k q F G B) (ha : Near k (m*a)) (b : ℝ) :
    leg F a (firstTime m p k) (start m) (uniform B) ≤
      firstError m p k (m*a) + 2*(ρ m * Real.sqrt q) ∧
    leg F a (firstTime m p k) (uniform G) (uniform B) ≤
      2*(ρ m * Real.sqrt (2*((q:ℝ)+1))) +
        (firstError m p k (m*a) + 2*(ρ m * Real.sqrt q)) ∧
    leg F b (lastTime m k) (uniform B) (uniform F) ≤
      2*(ρ m * Real.sqrt q) + lastError m k b := by
  have hm : 0 < m := by have := ht.1; omega
  obtain ⟨hg,R,rfl,h,hb⟩ := ht.endpoints
  have hp := ht.2.1
  have hi := endpoint a _ (h.first_pulse hm hp ha rfl) hb
  rw [norm_sub_rev] at hg hb
  exact ⟨hi,propagate (generator_hermitian _ _) _ hg hi,
    propagate (generator_hermitian _ _) _ hb (h.final_pulse hm ht.2.2.1 hp b)⟩

end Qatlib.Papers.WongMultimark16.Search.Physical
