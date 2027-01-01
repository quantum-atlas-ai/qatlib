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
# Reaching a chosen peak without falling below the starting amplitude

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


/-- A walk confined to the closed superlevel of its starting point. -/
def Ascent (G : SimpleGraph V) (ψ : V → ℝ) (x r : V) :=
  ∃ p : G.Walk x r, ∀ i ∈ p.support, ψ x ≤ ψ i

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- A higher neighbor with a valid route supplies a route for the current vertex. -/
theorem climb (hxy : G.Adj x y) (h : ψ x ≤ ψ y) (p : Ascent G ψ y z) :
    Ascent G ψ x z := by
  obtain ⟨p,hp⟩ := p
  refine ⟨.cons hxy p,?_⟩
  intro i hi
  rw [SimpleGraph.Walk.support_cons,List.mem_cons] at hi
  rcases hi with rfl | hi
  · exact le_rfl
  · exact h.trans (hp i hi)

omit [Fintype V] [DecidableEq V] in
/-- Every step in the induced peak set is along equal amplitudes. -/
theorem plateau {p q : {i : V // IsLocalMax G ψ i}}
    (walk : (G.induce {i | IsLocalMax G ψ i}).Walk p q) :
    Ascent G ψ p.val q.val := by
  induction walk with
  | nil =>
    refine ⟨.nil,?_⟩
    simp
  | @cons x y _ h _ ih =>
    have ha : G.Adj x.val y.val := h
    exact climb ha (y.property _ ha.symm) ih

omit [DecidableEq V] in
/-- Single-peakedness gives a superlevel route from every vertex to any selected peak. -/
theorem reach_peak (hs : IsSinglePeaked G ψ) (hr : IsLocalMax G ψ z) (x : V) :
    Ascent G ψ x z := by
  classical
  by_contra hx
  let U := Finset.univ.filter fun i => ¬Ascent G ψ i z
  have hm (i : V) : i ∈ U ↔ ¬Ascent G ψ i z := by simp [U]
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image U ψ ⟨x,(hm x).mpr hx⟩
  have hpeak : IsLocalMax G ψ a := by
    intro b hab
    by_contra! he
    have hb : ¬Ascent G ψ b z := fun hb => (hm a).mp ha (climb hab he.le hb)
    exact (hmax _ ((hm b).mpr hb)).not_gt he
  obtain ⟨walk⟩ := hs ⟨a,hpeak⟩ ⟨z,hr⟩
  exact (hm a).mp ha (plateau walk)

/-- Removing cycles retains the amplitude lower bound along the entire path. -/
theorem to_peak (hs : IsSinglePeaked G ψ) (hr : IsLocalMax G ψ z) (x : V) :
    ∃ p : G.Walk x z, p.IsPath ∧ ∀ i ∈ p.support, ψ x ≤ ψ i := by
  obtain ⟨p,hp⟩ := reach_peak hs hr x
  exact ⟨p.toPath.val,p.toPath.property,fun _ hi => hp _ (p.support_toPath_subset_support hi)⟩

omit [DecidableEq V] in
/-- A global maximizer is among the local maxima of (4). -/
theorem has_peak [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : V → ℝ) :
    ∃ x, IsLocalMax G ψ x := by
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ ψ Finset.univ_nonempty
  exact ⟨x,fun y _ => hx y (Finset.mem_univ _)⟩

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
