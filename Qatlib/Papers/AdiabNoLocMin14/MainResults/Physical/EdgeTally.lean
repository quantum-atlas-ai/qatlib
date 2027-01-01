/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.PeakGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Weighted sums along trails with no repeated undirected edge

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

/-- Half the sum over both orientations, so an undirected edge is charged once. -/
def tally (p : G.Walk x y) (F : V × V → ℝ) : ℝ :=
  (∑ e : V × V, if s(e.1,e.2) ∈ p.edges then F e else 0)/2

omit [DecidableRel G.Adj] in
/-- Zero cost for a trivial path. -/
theorem tally_nil (G : SimpleGraph V) (x : V) (F : V × V → ℝ) :
    tally (.nil : G.Walk x x) F = 0 := by simp [tally]

omit [DecidableRel G.Adj] in
/-- On a trail the first edge is charged exactly once. -/
theorem tally_cons (ha : G.Adj x y) (p : G.Walk y z) (ht : (Walk.cons ha p).IsTrail)
    (F : V × V → ℝ) (hF : ∀ i j, F (i,j) = F (j,i)) :
    tally (Walk.cons ha p) F = F (x,y)+tally p F := by
  have hn := ((Walk.isTrail_cons ha p).mp ht).2
  have he (e : V × V) :
      (if s(e.1,e.2) ∈ (Walk.cons ha p).edges then F e else 0) =
        (if e = (x,y) then F (x,y) else 0) + (if e = (y,x) then F (y,x) else 0) +
          (if s(e.1,e.2) ∈ p.edges then F e else 0) := by
    simp only [Walk.edges_cons,List.mem_cons]
    by_cases hu : e = (x,y)
    · subst e
      simp [hn,ha.ne]
    by_cases hv : e = (y,x)
    · subst e
      rw [ite_eq_right hu]
      simp [Sym2.eq_swap (a := y) (b := x),hn]
    have he' : s(e.1,e.2) ≠ s(x,y) := by
      rw [Ne,Sym2.eq_iff]
      rintro (⟨h1,h2⟩|⟨h1,h2⟩)
      · exact hu (Prod.ext h1 h2)
      · exact hv (Prod.ext h1 h2)
    simp [hu,hv,he']
  unfold tally
  rw [Finset.sum_congr rfl (fun e _ => he e)]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,hF y x]
  ring

omit [DecidableRel G.Adj] in
/-- The tally of nonnegative prices is nonnegative. -/
theorem tally_nonneg (p : G.Walk x y) {F : V × V → ℝ} (hF : ∀ e, 0 ≤ F e) :
    0 ≤ tally p F := by
  apply div_nonneg _ (by norm_num : (0:ℝ) ≤ 2)
  exact Finset.sum_nonneg fun e _ => by split; exact hF e; exact le_rfl

/-- Length in (61) before multiplication by the endpoint probabilities. -/
def resistance (ψ : V → ℝ) (p : G.Walk x y) :=
  tally p (fun e => (ψ e.1*ψ e.2)⁻¹)

/-- Energy on the trail in the ground-state transform. -/
def heat (ψ f : V → ℝ) (p : G.Walk x y) :=
  tally p (fun e => costEdge G ψ f e.1 e.2)

omit [DecidableRel G.Adj] in
/-- Positive amplitudes give nonnegative weighted lengths. -/
theorem resistance_nonneg (hp : ∀ i, 0 < ψ i) (p : G.Walk x y) :
    0 ≤ resistance ψ p := tally_nonneg _ fun _ =>
  inv_nonneg.mpr (mul_nonneg (hp _).le (hp _).le)

omit [DecidableRel G.Adj] in
/-- The resistance of a trail is additive on adjoining a fresh edge. -/
theorem resistance_step (ha : G.Adj x y) (p : G.Walk y z) (ht : (Walk.cons ha p).IsTrail)
    (ψ : V → ℝ) :
    resistance ψ (Walk.cons ha p) = (ψ x*ψ y)⁻¹+resistance ψ p :=
  tally_cons ha p ht _ (fun i j => by simp [mul_comm])

/-- The analogous identity for the actual energy. -/
theorem heat_step (ha : G.Adj x y) (p : G.Walk y z) (ht : (Walk.cons ha p).IsTrail)
    (ψ f : V → ℝ) :
    heat ψ f (Walk.cons ha p) = ψ x*ψ y*(f x-f y)^2+heat ψ f p := by
  unfold heat
  rw [tally_cons ha p ht _ (fun i j => edge_symm G ψ f i j)]
  simp only [costEdge,edge,ite_eq_left ha]

end Canonical

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
