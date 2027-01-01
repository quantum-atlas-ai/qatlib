/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.Domain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strong continuity of the actual direct-sum groups
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}
variable {U V : ℕ → ℝ → Gate Ambient} {u v z w : Space}

/-- One ambient action with a common physical time in every component. -/
def action (U : ℕ → ℝ → Gate Ambient) (t : ℝ) : Gate Space := joint (fun n => U n t)

/-- Restricting the action to component n gives the specified group. -/
theorem action_eval (U : ℕ → ℝ → Gate Ambient) (t : ℝ) (v : Space) (n : ℕ) :
    action U t v n = U n t (v n) := rfl

/-- The action preserves each individual channel. -/
theorem action_one (U : ℕ → ℝ → Gate Ambient) (t : ℝ) (n : ℕ) (a : Ambient) :
    action U t (channel n a) = channel n (U n t a) := joint_channel _ _ _

/-- The zero time identity holds simultaneously on every component. -/
theorem action_zero (h : ∀ n a, U n 0 a = a) (z : Space) : action U 0 z = z := by
  apply lp.ext
  funext n
  exact h n (z n)

/-- The ambient action obeys the group law on the entire sum. -/
theorem action_add (h : ∀ n s t a, U n (s+t) a = U n s (U n t a)) (s t : ℝ) (z : Space) :
    action U (s+t) z = action U s (action U t z) := by
  apply lp.ext
  funext n
  exact h n s t (z n)

/-- Strong continuity on finite superpositions of test packets. -/
theorem domain_continuous (h : ∀ n a, Continuous (fun t => U n t a)) (w : Domain) :
    Continuous (fun t => action U t (embed w)) := by
  induction w using DFinsupp.induction with
  | h0 => simp only [map_zero]; exact continuous_const
  | ha i b w _ _ ih =>
    simp only [map_add,embed_one,action_one]
    exact ((channel i).continuous.comp (h i _)).add ih

/-- An isometry estimate extends strong continuity to the full
Hilbert space, without any uniform differentiability assumption
on the sequence of component generators. -/
theorem full_continuous (h : ∀ n a, Continuous (fun t => U n t a)) (z : Space) :
    Continuous (fun t => action U t z) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [Metric.continuousAt_iff]
  intro ε he
  obtain ⟨v,hv⟩ := dense.exists_dist_lt z (show 0 < ε/3 by positivity)
  obtain ⟨δ,hδ,hg⟩ := Metric.continuousAt_iff.mp
    ((domain_continuous h v).continuousAt (x := t)) (ε/3) (by positivity)
  refine ⟨δ,hδ,fun s hs => ?_⟩
  have hx := hg hs
  have h₁ := dist_triangle (action U s z) (action U s (embed v)) (action U t z)
  have h₂ := dist_triangle (action U s (embed v)) (action U t (embed v)) (action U t z)
  rw [LinearIsometryEquiv.dist_map] at h₁ h₂
  rw [dist_comm (embed v)] at h₂
  linarith

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
