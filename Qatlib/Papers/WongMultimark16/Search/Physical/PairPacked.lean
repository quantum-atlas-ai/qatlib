/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.PackedDiagram
public import Qatlib.Papers.WongMultimark16.Search.Physical.PackedThreshold
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The seven color classes on the actual packed instance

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


namespace PackedDiagram

variable (e : Fin 2 ↪ Label m)

/-- The unique extra vertex, opposite a vertex of the full clique. -/
def lastMark := node (e.injective.ne (show (0 : Fin 2) ≠ 1 by decide))

/-- Exactly the three colored classes a, b and c are marked. -/
theorem positions :
    (data m).marks (paint (special e) table) = packed (e 0) (lastMark e) := by
  have ht : ∀ a b, table a b ∈ (data m).red ↔ a = 0 ∨ (a = 1 ∧ b = 0) := by
    simp only [data]
    decide
  have h₀ : ∀ i, special e i = 0 ↔ i = e 0 := special_eq e 0
  have h₁ : ∀ i, special e i = 1 ↔ i = e 1 := special_eq e 1
  ext1 v
  rw [Diagram.accepted,paint,ht,packed,Finset.mem_insert,in_rows,Finset.mem_singleton,
    same,h₀,h₁,h₀,or_comm]
  rfl

/-- The entire rate sequence reduces to the seven-dimensional subspace. -/
theorem dynamics (hm : 3 ≤ m) (L : List Pulse) :
    Module.finrank ℂ ((data m).space (paint (special e) table)) = 7 ∧
    chance (packed (e 0) (lastMark e)) (run (generator (packed (e 0) (lastMark e))) L (start m)) =
      chance (data m).red (run (data m).reduced L ((data m).input m)) := by
  rw [← positions]
  exact ⟨(realize e hm).dimension,(realize e hm).probability L⟩

/-- The numbered choice is the same family used in the counterexample. -/
theorem numbered (hm : 3 ≤ m) :
    (data m).marks (paint (special (listed (n := 2) (by omega))) table) = figureSixB m := by
  rw [positions,figureSixB,dite_eq_left (show 0 < m by omega)]
  rfl

end PackedDiagram

end Qatlib.Papers.WongMultimark16.Search.Physical
