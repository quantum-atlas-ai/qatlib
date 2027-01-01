/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.MinimumTest
public import Qatlib.Papers.AdiabNoLocMin14.MainResults.SourceMainResults
public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.ComplexLevels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two ordered energies of the graph Hamiltonian

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


open Qatlib.Concepts.GraphLaplacian.LaplacianPsd

/-- A symmetric potential term preserves the real stoquastic sign convention. -/
theorem graph_sign (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ) :
    IsStoquastic (hamiltonian G W) := by
  refine ⟨fun x y => hamiltonian_symm G W y x,?_⟩
  intro x y h
  rw [hamiltonian_apply,ite_eq_right h]
  split <;> norm_num

/-- The spectral theorem applies to the original, unshifted operator (2). -/
theorem graph_real (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ) :
    (hamiltonian G W).IsHermitian :=
  Matrix.IsHermitian.ext fun x y => by rw [star_trivial,hamiltonian_symm G W y x]

/-- A row equation in the degree notation of the original paper. -/
theorem site_eq (he : IsEigenstate G W ψ E) (x : V) :
    ((G.degree x:ℝ)+W x-E)*ψ x = ∑ y ∈ G.neighborFinset x, ψ y := by
  have eq := eigenEquation G he x
  rw [degree_eq_mathlib] at eq
  linarith

variable [Nonempty V]

/-- Lowest eigenvalue of the full Hamiltonian in the vertex basis. -/
def level (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ) :=
  low (graph_real G W)

/-- The second eigenvalue, counted with multiplicity, minus the lowest one. -/
def separation (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ) :=
  second (graph_real G W) - level G W

/-- The graph eigenvalues in this definition also give the physical complex gap. -/
theorem complex_separation (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ) :
    let h := lift_hermitian (graph_real G W)
    complexLow h = level G W ∧ h.eigenvalues (nextIndex V) - complexLow h = separation G W :=
  ⟨lift_low _,lift_gap _⟩

/-- The chosen nonnegative ground-state amplitudes. -/
def state (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ) (x : V) :=
  |ground (graph_real G W) x|

/-- The chosen amplitudes retain unit norm. -/
theorem state_mass (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ) :
    state G W ⬝ᵥ state G W = 1 := by
  unfold state
  rw [magnitude_mass,ground_unit]

/-- Normalization as a probability law on vertices. -/
theorem normalized (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ) :
    ∑ x, state G W x ^ 2 = 1 := by
  simpa only [sq,dotProduct] using state_mass G W

/-- Taking magnitudes preserves the ground equation, even at repeated levels. -/
theorem state_eq (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ) :
    IsEigenstate G W (state G W) (level G W) :=
  magnitude_ground (graph_real G W) (graph_sign _ _) (ground_eq _)

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
