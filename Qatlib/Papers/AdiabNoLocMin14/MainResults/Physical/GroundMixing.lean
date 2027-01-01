/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.GroundKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The common limiting distribution of the physical walk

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


open Chain

/-- The limit in (15) follows from the walk, without assuming convergence. -/
theorem common_limit (hc : G.Connected) (he : IsEigenstate G W ψ E)
    (hp : ∀ i, 0 < ψ i) (hE : E < 0)
    (hd : ∀ x, (G.degree x:ℝ)+W x < 0) (hn : ∑ i, ψ i^2 = 1) :
    Common (walkMatrix G W ψ E) (fun i => ψ i^2) :=
  reaches ⟨walkNonneg G W ψ E (fun x => (hd x).le) hp hE,
    walkMatrix_row_sum G he hp hE.ne⟩
    (walk_irreducible hc he hp hE (fun x => (hd x).le))
    (hold hd hp hE) (walk_reversible G W hp hE) hn

variable [Nontrivial V]

/-- Interpreting (26)–(29) with unit norm and the strict sign of the initial construction. -/
theorem ground_walk (hc : G.Connected) (hd : ∀ i, W i < -(G.maxDegree:ℝ)) :
    let K := walkMatrix G W (state G W) (level G W)
    let π := fun i => state G W i ^ 2
    level G W < 0 ∧ Stochastic K ∧ Reversible K π ∧ Common K π ∧
      Chain.Irreducible K ∧ Aperiodic K ∧ (∀ i, 0 < K i i) ∧
      (∀ ρ, Common K ρ → ρ = π) ∧ (∀ ρ, ρ ᵥ* K = ρ → ∑ i, ρ i = 1 → ρ = π) := by
  have he := state_eq G W
  have hp := state_pos hc W
  have hdiag := strict_diagonal hd
  have hw := fun i => (hdiag i).le
  have hE := negative_level hc he hp hw
  have hl := common_limit hc he hp hE hdiag (normalized G W)
  obtain ⟨hi,ha⟩ := hl.necessary (fun i => pow_pos (hp i) _)
  exact ⟨hE,⟨walkNonneg _ _ _ _ hw hp hE,walkMatrix_row_sum _ he hp hE.ne⟩,
    walk_reversible G W hp hE,hl,hi,ha,hold hdiag hp hE,
    fun _ hr => hr.unique hl,fun _ hf hn => hl.identify hf hn⟩

omit [Nontrivial V] in
/-- The zero potential shows why a sign shift is necessary for negative ground energy. -/
theorem unshifted [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℝ) :
    level G (fun _ => a) = a := by
  have he : IsEigenstate G (fun _ => a) 1 a := by
    funext i
    rw [hamiltonian_mulVec,Qatlib.Concepts.GraphLaplacian.LaplacianPsd.degree_eq_mathlib]
    simp
  exact (lowest_of_pos he fun _ => zero_lt_one).symm

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
