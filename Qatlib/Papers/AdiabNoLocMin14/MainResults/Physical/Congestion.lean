/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.TrailEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Load on an undirected edge from all ordered endpoint pairs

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


namespace Canonical

open SimpleGraph

/-- The choices of section 5.1. Repeated vertices are allowed; repeated edges are not. -/
structure Routes (G : SimpleGraph V) where
  /-- Selected walk for each ordered pair. -/
  go : ∀ i j : V, G.Walk i j
  /-- Every selected walk is a trail. -/
  trail : ∀ i j, (go i j).IsTrail
  /-- A coincident pair has no route cost. -/
  same : ∀ i, go i i = .nil

variable (Γ : Routes G)

/-- One pair's contribution, before testing whether the route uses the chosen edge. -/
def traffic (ψ : V → ℝ) (p : V × V) :=
  ψ p.1^2 * ψ p.2^2 * resistance ψ (Γ.go p.1 p.2)

/-- Contribution to the load on edge e in equation (61). -/
def via (ψ : V → ℝ) (e p : V × V) :=
  if s(e.1,e.2) ∈ (Γ.go p.1 p.2).edges then traffic Γ ψ p else 0

/-- Sum over ordered pairs whose walks traverse an undirected edge. -/
def load (ψ : V → ℝ) (e : V × V) := ∑ p, via Γ ψ e p

omit [DecidableRel G.Adj] in
/-- A nonedge is never visited. -/
theorem outside {e : V × V} (hn : ¬G.Adj e.1 e.2) (ψ : V → ℝ) : load Γ ψ e = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  rw [via,ite_eq_right]
  exact fun h => hn ((Γ.go p.1 p.2).adj_of_mem_edges h)

omit [DecidableRel G.Adj] in
/-- The two directions of an edge refer to the same traffic. -/
theorem reverse_load (ψ : V → ℝ) (i j : V) : load Γ ψ (i,j) = load Γ ψ (j,i) := by
  unfold load via
  dsimp only
  rw [Sym2.eq_swap (a := i) (b := j)]

omit [DecidableRel G.Adj] in
/-- Terms of the traffic sum are nonnegative. -/
theorem via_nonneg (hp : ∀ i, 0 < ψ i) (e p : V × V) : 0 ≤ via Γ ψ e p := by
  rw [via]
  split
  · exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (resistance_nonneg hp _)
  · exact le_rfl

/-- Interchanging the edge and pair sums counts each edge once in either order. -/
theorem swap (ψ f : V → ℝ) :
    (∑ p, traffic Γ ψ p * heat ψ f (Γ.go p.1 p.2)) =
      (∑ e : V × V, load Γ ψ e * costEdge G ψ f e.1 e.2)/2 := by
  simp only [heat,tally,load,← mul_div_assoc,Finset.mul_sum,Finset.sum_mul,
    ← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p _ => ?_
  rw [via]
  split <;> simp

/-- A uniform load bound controls every centered test. -/
theorem compare (hp : ∀ i, 0 < ψ i) (hn : ∑ i, ψ i^2 = 1) (hu : u ⬝ᵥ ψ = 0)
    (hb : ∀ e, load Γ ψ e ≤ a) :
    2*(u ⬝ᵥ u) ≤ a*edgeForm G ψ (u/ψ) := by
  let f := u/ψ
  rw [← test_variance hp hn hu]
  refine le_trans (b := ∑ p, traffic Γ ψ p*heat ψ f (Γ.go p.1 p.2)) ?_ ?_
  · refine Finset.sum_le_sum fun p _ => ?_
    rw [traffic,mul_assoc _ (resistance _ _)]
    exact mul_le_mul_of_nonneg_left (cauchy hp f _ (Γ.trail _ _))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [swap,edgeForm,← mul_div_assoc,← Fintype.sum_prod_type
    (f := fun e : V × V => costEdge G ψ f e.1 e.2),Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hb e) (edge_nonneg hp f _ _)

end Canonical

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
