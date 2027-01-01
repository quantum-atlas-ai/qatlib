/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.FlowGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The boundary and its normalization in equations (34)–(38)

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


open Qatlib.Concepts.GraphSpectral.SpectralCheeger

variable {P : ReversibleFlow V}

/-- Equation (38). No normalization is needed for an individual side. -/
def side (ψ : V → ℝ) (S : Finset V) := ∑ i ∈ S, ψ i^2

/-- Equations (35)–(36), counting only adjacent pairs and only one orientation. -/
def frontier (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : V → ℝ) (S : Finset V) :=
  ∑ i ∈ S, ∑ j ∈ Sᶜ, edge G ψ i j

/-- The two-sided ratio in (34). -/
def ratio (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : V → ℝ) (S : Finset V) :=
  frontier G ψ S / min (side ψ S) (side ψ Sᶜ)

/-- All nondegenerate ratios. At a positive state these range over all nontrivial cuts. -/
def ratios (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : V → ℝ) : Set ℝ :=
  {r | ∃ S : Finset V, 0 < side ψ S ∧ 0 < side ψ Sᶜ ∧ r = ratio G ψ S}

/-- The Hamiltonian conductance of the article. -/
def bottleneck (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : V → ℝ) :=
  sInf (ratios G ψ)

omit [Fintype V] [DecidableEq V] in
/-- Full support makes the positive-mass and nonempty-side conventions identical. -/
theorem side_pos (hp : ∀ i, 0 < ψ i) (S : Finset V) :
    0 < side ψ S ↔ S.Nonempty := by
  constructor
  · intro h
    by_contra he
    simp [side,Finset.not_nonempty_iff_eq_empty.mp he] at h
  exact fun h => Finset.sum_pos (fun i _ => sq_pos_of_pos (hp i)) h

/-- The two side masses add to one for a normalized state. -/
theorem sides (hn : ∑ i, ψ i^2 = 1) (S : Finset V) :
    side ψ S + side ψ Sᶜ = 1 :=
  (Finset.sum_add_sum_compl S (fun i => ψ i^2)).trans hn

/-- Reversing the cut interchanges the ordered pairs and preserves the ratio. -/
theorem complement (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : V → ℝ) (S : Finset V) :
    ratio G ψ Sᶜ = ratio G ψ S := by
  rw [ratio,ratio,compl_compl,min_comm]
  congr 1
  rw [frontier,frontier,compl_compl,Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => edge_flip G ψ j i

/-- A boundary sum is the rescaled flow of the same cut. -/
theorem frontier_eq (hw : ∀ i j, i ≠ j → -E*P.weight i j = edge G ψ i j)
    (S : Finset V) : frontier G ψ S = -E*P.cutFlow S := by
  have hs : P.cutFlow S = ∑ i ∈ S, ∑ j ∈ Sᶜ, P.weight i j := by
    unfold ReversibleFlow.cutFlow
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr
    · ext j
      simp
    · exact fun _ _ => rfl
  rw [frontier,hs]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  exact (hw i j fun e => Finset.mem_compl.mp hj (e ▸ hi)).symm

omit [DecidableEq V] in
/-- Conversion of stationary mass to the squared ground-state amplitudes. -/
theorem side_eq (h : ∀ i, P.mass i = ψ i^2) (S : Finset V) :
    side ψ S = setMass P.mass S :=
  Finset.sum_congr rfl fun i _ => (h i).symm

omit [DecidableEq V] in
/-- Either choice of side can be used to split the stationary law. -/
theorem side_total (h : ∀ i, P.mass i = ψ i^2) : ∑ i, ψ i^2 = 1 :=
  (Finset.sum_congr rfl fun i _ => (h i).symm).trans P.total

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
