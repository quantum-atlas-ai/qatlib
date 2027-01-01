/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.VertexMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Estimating the energy spent on a simple path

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


/-- The part of the edge form internal to a finite set. -/
def internal (G : SimpleGraph V) [DecidableRel G.Adj] (ψ f : V → ℝ) (S : Finset V) :=
  (∑ i ∈ S, ∑ j ∈ S, costEdge G ψ f i j)/2

omit [Fintype V] [DecidableEq V] in
/-- The energy retained on any set of vertices is nonnegative. -/
theorem internal_nonneg (hp : ∀ i, 0 < ψ i) (f : V → ℝ) (S : Finset V) :
    0 ≤ internal G ψ f S :=
  div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    edge_nonneg hp f i j) (by norm_num)

omit [DecidableEq V] in
/-- Restricting both endpoints can only decrease the total energy. -/
theorem internal_le (hp : ∀ i, 0 < ψ i) (f : V → ℝ) (S : Finset V) :
    internal G ψ f S ≤ edgeForm G ψ f := by
  apply div_le_div_of_nonneg_right _ (show (0:ℝ) ≤ 2 by norm_num)
  exact (Finset.sum_le_sum fun i _ => Finset.sum_le_univ_sum_of_nonneg
    (edge_nonneg (G := G) hp f i)).trans (Finset.sum_le_univ_sum_of_nonneg
      fun i => Finset.sum_nonneg fun j _ => edge_nonneg hp f i j)

omit [Fintype V] in
/-- Inserting a fresh vertex adds exactly its edges to the old set. -/
theorem internal_insert (G : SimpleGraph V) [DecidableRel G.Adj] (ψ f : V → ℝ)
    {S : Finset V} (hx : x ∉ S) :
    internal G ψ f (insert x S) =
      (∑ i ∈ S, costEdge G ψ f x i) + internal G ψ f S := by
  have hd : costEdge G ψ f x x = 0 := by simp [costEdge]
  have hs : (∑ i ∈ S, costEdge G ψ f i x) = ∑ i ∈ S, costEdge G ψ f x i :=
    Finset.sum_congr rfl fun i _ => edge_symm G ψ f i x
  unfold internal
  simp only [Finset.sum_insert hx,hd,Finset.sum_add_distrib,hs]
  ring

omit [Fintype V] in
/-- The next edge of a simple path is paid for once, in either direction. -/
theorem prepend_edge (hp : ∀ i, 0 < ψ i) (f : V → ℝ)
    {S : Finset V} (hx : x ∉ S) (hy : y ∈ S) :
    costEdge G ψ f x y + internal G ψ f S ≤ internal G ψ f (insert x S) := by
  rw [internal_insert G ψ f hx]
  exact add_le_add_left (Finset.single_le_sum (fun i _ => edge_nonneg hp f x i) hy) _

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
