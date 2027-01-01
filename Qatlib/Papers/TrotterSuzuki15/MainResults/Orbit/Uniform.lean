/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform raw-product bounds on one compact target trajectory

We study the fixed-state version of the product estimate (5) in [TrotterSuzuki15].
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory DomainFlow
open UniformSpace Filter Set
open scoped Topology InnerProductSpace

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {J : Type} [Fintype J] {H : J → Operator D} {U : ℝ → Gate (Completion D)}
variable {A B X Y : Operator D} {v w : D} {z : ℝ → D} {t x y a b C M h : ℝ}
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- A compressed time variable stays on the given trajectory. This
lets the closed-sublevel propagation theorem include the endpoints. -/
theorem projected (hU : Generated X U) (hz : Along U v z (Icc a b))
    (hh : ∀ i, Testable (H i)) (he : ∀ i, ad X (H i) ∈ hull H)
    {u : ℝ → ℝ} (hu : Continuous u) (hs : ∀ t, u t ∈ Icc a b)
    (hd : ∀ x y, dist (u x) (u y) ≤ dist x y) :
    ∃ r, 0 < r ∧ Doubles (fun s => gauge X H (z (u s))) r := by
  obtain ⟨K,hk,hg⟩ := coefficient he
  apply doubles_of_estimate (fun _ => nonneg _ _ _) hk
  intro x y M hm hb
  have ha : Along U v z (uIcc (u x) (u y)) :=
    fun t ht => hz t (uIcc_subset_Icc (hs x) (hs y) ht)
  have hm' (t) (ht : t ∈ uIcc (u x) (u y)) : gauge X H (z t) ≤ M := by
    obtain ⟨s,hs',rfl⟩ := intermediate_value_uIcc (a := x) (b := y) hu.continuousOn ht
    exact hb s hs'
  exact (local_bound hU ha hh hk hg hm hm').trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (hd x y) (mul_nonneg hk hm)) _)

/-- A compact exact trajectory in the algebraic domain is bounded
in every finite test family stable under the adjoint action of X.
Neither the input domain nor the target path has to be invariant
under any of the physical pulses. -/
theorem bounded (hU : Generated X U) (hz : Along U v z (Icc a b)) (hab : a ≤ b)
    (hh : ∀ i, Testable (H i)) (he : ∀ i, ad X (H i) ∈ hull H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ∀ i, ‖H i (z t)‖ ≤ M := by
  let u := fun t => (projIcc a b hab t : ℝ)
  have hu : Continuous u := (LipschitzWith.projIcc hab).continuous.subtype_val
  have hs : ∀ t, u t ∈ Icc a b := fun t => (projIcc a b hab t).property
  have hd (x y) : dist (u x) (u y) ≤ dist x y := by
    simpa only [NNReal.coe_one, one_mul] using! (LipschitzWith.projIcc hab).dist_le_mul x y
  obtain ⟨r,hr,h⟩ := projected hU hz hh he hu hs hd
  have hc := gauge_closed hU hz hh hu hs
  obtain ⟨M,hM⟩ := compact_bound (isCompact_Icc (a := a) (b := b))
    fun t _ => all_limited hc hr h t
  refine ⟨max M 0,le_max_right _ _,fun t ht i => ?_⟩
  have hp : gauge X H (z (u t)) ≤ M := hM (mem_image_of_mem _ ht)
  have hw : u t = t := by simp [u,projIcc_of_mem hab ht]
  rw [hw] at hp
  exact ((gauge_le (le_max_right M (0:ℝ))).mp (hp.trans (le_max_left _ _))).1 i

end Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit
