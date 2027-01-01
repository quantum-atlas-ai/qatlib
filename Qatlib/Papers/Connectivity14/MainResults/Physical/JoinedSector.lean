/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.JoinedSpectrum
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Sector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Continuous-time dynamics in the exact five-row reduction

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

namespace Joined

variable {i j l : Fin m} {p q : Bool} {z : ℂ}

/-- Five-row Hamiltonian before any asymptotic simplification. -/
def fiveSearch (m : ℕ) (γ : ℝ) := (-(γ:ℂ)) • five m - mark 0

/-- The normalized cell coordinates of the initial vector. -/
def fiveInput (m : ℕ) := groupedInput (sizes m) (ρ (2*m))

/-- The initial state is in the five-color sector. -/
theorem initial_five (hm : 3 ≤ m) (j i : Fin m) :
    colors (cell j i) (sizes m) (fiveInput m) = start m :=
  initial _ (sizes_pos hm) (uniform m)

/-- The marked search operator leaves this sector invariant at every rate. -/
theorem drive (hm : 3 ≤ m) (hi : i ≠ j) (γ : ℝ) (g : EuclideanSpace ℂ (Fin 5)) :
    op (graphRate j i γ) (colors (cell j i) (sizes m) g) =
      colors (cell j i) (sizes m) (op (fiveSearch m γ) g) := by
  rw [graphRate,oracle,Complex.ofReal_neg]
  exact sector (J:=colors (cell j i) (sizes m)) (-(γ:ℂ)) (intertwine hm hi)
    (oracle_intertwine j i) g

/-- Exact propagation through the full graph, for every switching list. -/
theorem five_run (hm : 3 ≤ m) (hi : i ≠ j) (L : List Pulse) :
    run (graphRate j i) L (start m) =
      embed j i (run (fiveSearch m) L (fiveInput m)) := by
  rw [← initial_five hm j i]
  exact restricted_run (drive hm hi) L _

/-- Read the physical success amplitude directly in five dimensions. -/
theorem five_amplitude (hm : 3 ≤ m) (hi : i ≠ j) (L : List Pulse) :
    run (graphRate j i) L (start m) (false,i) = run (fiveSearch m) L (fiveInput m) 0 := by
  rw [five_run hm hi]
  exact singleton_at (f:=cell j i) (d:=sizes m) ((red j i _).mpr rfl) rfl _

end Joined

end Qatlib.Papers.Connectivity14.MainResults.Physical
