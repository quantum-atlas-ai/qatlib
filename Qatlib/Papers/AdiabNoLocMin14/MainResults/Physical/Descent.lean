/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.GraphOperator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strict descent and sublevel connectivity in a finite simple graph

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


/-- Every point except the designated root has a strictly cheaper neighbor. -/
def Descent (G : SimpleGraph V) (W : V → ℝ) (z : V) :=
  ∀ x, x ≠ z → ∃ y, G.Adj x y ∧ W y < W x

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- The root is the unique minimizer, including among weak local minima. -/
theorem Descent.minimum (h : Descent G W z) (x : V) : W z ≤ W x := by
  obtain ⟨y,_,hy⟩ := Finset.exists_min_image Finset.univ W ⟨z,Finset.mem_univ _⟩
  have e : y = z := by
    by_contra he
    obtain ⟨t,_,ht⟩ := h y he
    exact (hy t (Finset.mem_univ _)).not_gt ht
  subst y
  exact hy x (Finset.mem_univ _)

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- A weak local minimum under strict descent must be the global root. -/
theorem Descent.only (h : Descent G W z) (x : V) :
    (∀ y, G.Adj x y → W x ≤ W y) ↔ x = z := by
  refine ⟨fun hm => ?_,fun e y _ => e.symm ▸ h.minimum y⟩
  by_contra he
  obtain ⟨y,ha,hy⟩ := h x he
  exact (hm y ha).not_gt hy

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Otherwise a cheapest point outside the root component has nowhere to descend. -/
theorem Descent.connected (h : Descent G W z) : G.Connected := by
  classical
  let _ : Nonempty V := ⟨z⟩
  suffices hr : ∀ x, G.Reachable z x from
    ⟨fun x y => (hr x).symm.trans (hr y)⟩
  intro x
  by_contra hx
  let U := Finset.univ.filter fun i => ¬G.Reachable z i
  have hu (i : V) : i ∈ U ↔ ¬G.Reachable z i := by simp [U]
  obtain ⟨a,ha,hle⟩ := Finset.exists_min_image U W ⟨x,(hu x).mpr hx⟩
  have hn := (hu _).mp ha
  have haz : a ≠ z := by
    rintro rfl
    exact hn ⟨.nil⟩
  obtain ⟨i,hadj,hi⟩ := h a haz
  have hni : i ∈ U := (hu _).mpr fun hr => hn (hr.trans hadj.symm.reachable)
  exact (hle i hni).not_gt hi

omit [DecidableEq V] in
/-- The same descent applies after restricting to any nonempty strict sublevel. -/
theorem Descent.basin (h : Descent G W z) : IsSingleBasin G W := by
  classical
  intro E x y
  let S : Set V := {i | W i < E}
  let r : S := ⟨z,(h.minimum x.val).trans_lt x.property⟩
  have hs : Descent (G.induce S) (fun i => W i.val) r := by
    intro i hi
    obtain ⟨a,ha,hle⟩ := h i.val fun e => hi (Subtype.ext e)
    exact ⟨⟨a,hle.trans i.property⟩,ha,hle⟩
  exact hs.connected.preconnected x y

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
