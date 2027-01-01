/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.Sector
public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexProgram
public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexSpectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact seven-row switching algorithm on a physical register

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

namespace Simplex

variable {i j l o p q : Label m} {u v w z : Vertex m}

/-- The seven-row adjacency is M times the identity minus the
normalized quotient of the Laplacian. -/
def sevenAdj (m : ℕ) := (m:ℂ) • (1 : Matrix (Fin 7) (Fin 7) ℂ) - seven m

/-- Physical reduced search Hamiltonian at arbitrary rate. -/
def sevenSearch (m : ℕ) (γ : ℝ) := (-(γ:ℂ)) • sevenAdj m - mark 0

/-- Normalized cell coordinates of the true simplex input. -/
def sevenInput (m : ℕ) := groupedInput (sizes m) (ρ (m*(m+1)))

/-- Reduction of the initial state. -/
theorem initial_seven (hm : 3 ≤ m) (u : Vertex m) :
    colors (cell u) (sizes m) (sevenInput m) = start m :=
  initial _ (sizes_pos hm) start_at

/-- Adjacency transfer on every normalized class vector. -/
theorem adj_sector (hm : 3 ≤ m) (u : Vertex m) (g : EuclideanSpace ℂ (Fin 7)) :
    op (adjacency m) (colors (cell u) (sizes m) g) =
      colors (cell u) (sizes m) (op (sevenAdj m) g) := by
  let J := colors (cell u) (sizes m)
  have he : op (laplacian m) (J g) = J (op (seven m) g) := intertwine hm u g
  have hl : op (laplacian m) (J g) = (m:ℂ) • J g - op (adjacency m) (J g) := by
    rw [laplacian,map_sub,map_smul,map_one]
    rfl
  have hs : op (sevenAdj m) g = (m:ℂ) • g - op (seven m) g := by
    rw [sevenAdj,map_sub,map_smul,map_one]
    rfl
  change op (adjacency m) (J g) = J (op (sevenAdj m) g)
  rw [hs,map_sub,map_smul,← he,hl,sub_sub_cancel]

/-- The marked Hamiltonian preserves the seven classes at all rates. -/
theorem drive (hm : 3 ≤ m) (u : Vertex m) (γ : ℝ) (g : EuclideanSpace ℂ (Fin 7)) :
    op (search u γ) (colors (cell u) (sizes m) g) =
      colors (cell u) (sizes m) (op (sevenSearch m γ) g) :=
  sector (-(γ:ℂ)) (adj_sector hm u)
    (mark_sector (d:=sizes m) (fun _ => marked_cell) rfl) g

/-- Full propagation, even if the number of rate changes varies with M. -/
theorem seven_run (hm : 3 ≤ m) (u : Vertex m) (L : List Pulse) :
    run (search u) L (start m) = embed u (run (sevenSearch m) L (sevenInput m)) := by
  rw [← initial_seven hm u]
  exact restricted_run (drive hm u) L _

/-- The original two-stage success probability can thus be evaluated
with a seven-dimensional computation, without approximating the dynamics. -/
theorem seven_success (hm : 3 ≤ m) (u : Vertex m) (γ : ℝ) :
    success u γ = ‖run (sevenSearch m) (program m γ) (sevenInput m) 0‖^2 := by
  rw [success,← execute,seven_run hm]
  have he := singleton_at (f:=cell u) (d:=sizes m)
    (marked_cell.mpr (rfl : u = u)) rfl (run (sevenSearch m) (program m γ) (sevenInput m))
  exact congrArg (fun z : ℂ => ‖z‖^2) he

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
