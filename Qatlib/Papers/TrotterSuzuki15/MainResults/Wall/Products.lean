/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Reverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A lower-bound tool for all products of the specified physical groups
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}
variable {w u : Test δ} {a b : ℝ}
variable {U V : ℝ → Gate Ambient}

/-- A physical factor with an arbitrary real duration. Both
ambient groups are fixed through their individual core data. -/
def Factor (hd : 0 < δ) (G : Gate Ambient) :=
  ∃ U : ℝ → Gate Ambient, (Generated drift.gen U ∨ ReverseExtension hd U) ∧
    ∃ s : ℝ, G = U s

/-- Equivalently, each factor comes from the forward group or
the one fixed reverse group, at any signed duration. -/
theorem factor_iff (hd : 0 < δ) (G : Gate Ambient) :
    Factor hd G ↔ ∃ t : ℝ, G = right t ∨ G = left hd t := by
  constructor
  · rintro ⟨U,h,s,rfl⟩
    refine ⟨s,?_⟩
    rcases h with h|h
    · exact .inl (congrFun h.unique s)
    exact .inr (congrFun (h.unique hd) s)
  rintro ⟨t,h|h⟩
  · exact ⟨right,.inl drift.generated,t,h⟩
  exact ⟨left hd,.inr (reverse_full hd),t,h⟩

/-- One reverse pulse at any real duration is close to a pure
translation, as a uniform bound on every input. -/
theorem close_reverse (hd : 0 < δ) (s : ℝ) (z : Ambient) :
    dist (left hd s z) (right (-s) z) ≤ δ*‖z‖ := by
  rw [left_apply]
  refine (dist_triangle _ (right (-s) ((wrap hd).symm z)) _).trans ?_
  rw [LinearIsometryEquiv.dist_map]
  refine (add_le_add (wrap_dist hd _) (unwrap_dist hd z)).trans ?_
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  exact le_of_eq (by ring)

/-- Each allowed pulse is within δ of a translation on the
whole unit ball, with no dependence on its duration. -/
theorem close_factor (hd : 0 < δ) {G : Gate Ambient} (h : Factor hd G) :
    ∃ t : ℝ, ∀ z : Ambient, dist (G z) (right t z) ≤ δ*‖z‖ := by
  obtain ⟨t,rfl|rfl⟩ := (factor_iff hd G).mp h
  · exact ⟨t,fun z => by rw [dist_self];positivity⟩
  exact ⟨-t,close_reverse hd t⟩

/-- Any list of n allowed pulses lies within nδ of a single
translation on the unit ball. Neither order nor duration is
constrained beyond the physical gate set. -/
theorem close_product (hd : 0 < δ) (xs : List (Gate Ambient)) (h : ∀ G ∈ xs, Factor hd G) :
    ∃ t : ℝ, ∀ z : Ambient, dist (product xs z) (right t z) ≤ xs.length*δ*‖z‖ := by
  have hr := right_realizes δ
  induction xs with
  | nil =>
    exact ⟨0,fun z => by rw [hr.2.1,List.length_nil,Nat.cast_zero,zero_mul,zero_mul]
                         exact (dist_self z).le⟩
  | cons G gs ih =>
    obtain ⟨s,hs⟩ := close_factor hd (h G List.mem_cons_self)
    obtain ⟨t,ht⟩ := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    refine ⟨s+t,fun z => ?_⟩
    rw [product,LinearIsometryEquiv.trans_apply,hr.2.2.1]
    refine (dist_triangle _ (G (right t z)) _).trans ?_
    rw [LinearIsometryEquiv.dist_map]
    exact (add_le_add (ht z) (hs _)).trans_eq (by
      rw [LinearIsometryEquiv.norm_map,List.length_cons,Nat.cast_succ]
      ring)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
