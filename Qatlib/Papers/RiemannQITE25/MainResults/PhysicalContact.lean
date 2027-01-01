/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.WireSeparation
public import Qatlib.Papers.RiemannQITE25.MainResults.FlagLimit

@[expose] public section

/-!
# A two-wire interaction in a larger register

The writer on pp. 5–6 of arXiv:2504.01065v1 is allowed to pick any
two physical wires. A pair inside a designated triple gives one layer
on that triple and independent rotations on the remaining wires.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.PhysicalContact

open Matrix WireSeparation FlagLayers FlagObstruction FlagLimit

/-- One two-wire unitary with free rotations on the untouched wires.
Local changes of basis on the selected wires can be absorbed into the unitary. -/
structure Gate (W : Type) where
  /-- First physical wire of the ordered pair. -/
  first : W
  /-- Second physical wire of the ordered pair. -/
  second : W
  /-- Interaction on that pair. -/
  pair : Double
  /-- Local rotations on all other wires. -/
  rest : W → Single

variable {W : Type} [DecidableEq W]

/-- The support of the possible interaction, irrespective of spectator gates. -/
def endpoints (g : Gate W) : Finset W := {g.first,g.second}

/-- Two different physical wires are required. -/
def Legal (g : Gate W) := g.first ≠ g.second

/-- The ordered computational label on the designated triple. -/
def read (a b t : W) (x : Bits W) : Pair × Bool := ((x a,x b),x t)

variable [Fintype W]

/-- Matrix entries on the full register. -/
def action (g : Gate W) : Map W :=
  contact g.first g.second g.pair.val fun i => (g.rest i).val

/-- Separation holds whenever the cut does not split the pair. -/
theorem separated {S : Finset W} (g : Gate W) (h : g.first ∈ S ↔ g.second ∈ S) :
    Separate S (action g) := contact_separate h _ _

private theorem peel (i j k : W) (hi : k ≠ i) (hj : k ≠ j)
    (U : Double) (A : W → Single) (y x : Bits W) :
    action ⟨i,j,U,A⟩ y x =
      (U.val (y i,y j) (x i,x j) * (A k).val (y k) (x k)) *
      factors ({i,j,k}ᶜ) (fun l => (A l).val) y x := by
  let R := ((Finset.univ : Finset W).erase i).erase j
  have hk : k ∈ R := by simp [R,hj,hi]
  have he : R.erase k = ({i,j,k} : Finset W)ᶜ := by
    ext l
    simp [R]
    tauto
  simp only [action, contact, factors, of_apply]
  rw [← Finset.mul_prod_erase R (fun l => (A l).val (y l) (x l)) hk,he,mul_assoc]

/-- Restricting a physical contact to three wires gives one of the
three possible pair layers, with an explicit spectator factor. -/
theorem restrict {a b t : W} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    {g : Gate W} (hg : Legal g) (h : endpoints g ⊆ {a,b,t}) :
    ∃ L : Layer, ∀ y x, action g y x = layer L (read a b t y) (read a b t x) *
      factors ({a,b,t}ᶜ) (fun i => (g.rest i).val) y x := by
  rcases g with ⟨i,j,U,A⟩
  change i ≠ j at hg
  have hi : i ∈ ({a,b,t} : Finset W) := h (by simp [endpoints])
  have hj : j ∈ ({a,b,t} : Finset W) := h (by simp [endpoints])
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  case inl.inl => contradiction
  case inr.inl.inr.inl => contradiction
  case inr.inr.inr.inr => contradiction
  · refine ⟨.both U (A t),fun y x => ?_⟩
    rw [peel i j t hat.symm hbt.symm U A]
    rfl
  · refine ⟨.first U (A b),fun y x => ?_⟩
    rw [peel i j b hab.symm hbt U A,
      show ({i,j,b} : Finset W) = {i,b,j} by ext; simp; tauto]
    exact congrArg (· * _) (mul_comm _ _)
  · refine ⟨.both (exchange U) (A t),fun y x => ?_⟩
    rw [peel i j t hbt.symm hat.symm U A,
      show ({i,j,t} : Finset W) = {j,i,t} by ext; simp; tauto]
    rfl
  · refine ⟨.second U (A a),fun y x => ?_⟩
    rw [peel i j a hab hat U A,
      show ({i,j,a} : Finset W) = {a,i,j} by ext; simp; tauto]
    exact congrArg (· * _) (mul_comm _ _)
  · refine ⟨.first (exchange U) (A b),fun y x => ?_⟩
    rw [peel i j b hbt hab.symm U A,
      show ({i,j,b} : Finset W) = {j,b,i} by ext; simp; tauto]
    exact congrArg (· * _) (mul_comm _ _)
  · refine ⟨.second (exchange U) (A a),fun y x => ?_⟩
    rw [peel i j a hat hab U A,
      show ({i,j,a} : Finset W) = {a,j,i} by ext; simp; tauto]
    exact congrArg (· * _) (mul_comm _ _)

end Qatlib.Papers.RiemannQITE25.MainResults.PhysicalContact
