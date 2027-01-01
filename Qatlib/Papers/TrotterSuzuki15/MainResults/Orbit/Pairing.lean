/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fixed domain tests for general ordered products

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

variable {S : Set ℝ}

/-- Every fixed test can be moved across this operator within the
algebraic domain. There is no ambient boundedness requirement. -/
def Testable (A : Operator D) : Prop :=
  ∀ w : D, ∃ u : D, ∀ v : D, ⟪w, A v⟫ = ⟪u, v⟫

/-- Skew generators admit domain tests. -/
theorem testable_skew (h : Skew X) : Testable X := by
  intro w
  exact ⟨-X w, fun v => by rw [inner_neg_left, h]⟩

/-- An empty product admits the same test. -/
theorem testable_one : Testable (1 : Operator D) :=
  fun w => ⟨w, fun _ => rfl⟩

/-- Domain tests compose in the reverse order to the raw generators. -/
theorem Testable.mul (ha : Testable A) (hb : Testable B) : Testable (A * B) := by
  intro w
  obtain ⟨u,hu⟩ := ha w
  obtain ⟨z,hz⟩ := hb u
  exact ⟨z,fun v => (hu (B v)).trans (hz v)⟩

/-- Weak differentiation of a product on just the specified arc. -/
theorem Testable.derivative (ha : Testable A) (hU : Generated X U)
    (hz : Along U v z S) (ht : t ∈ S) (w : D) :
    HasDerivWithinAt (fun s => ⟪w, A (z s)⟫) ⟪w, A (X (z t))⟫ S t := by
  obtain ⟨u,hu⟩ := ha w
  have hd := (hasDerivAt_const t (u : Completion D)).inner ℂ (along_velocity hU hz ht)
  rw [inner_zero_left,add_zero,Completion.inner_coe] at hd
  rw [hu]
  apply hd.hasDerivWithinAt.congr_of_mem _ ht
  intro s hs
  rw [hu,← hz s hs,Completion.inner_coe]

/-- The norm sublevels remain closed after any continuous time
parametrization into the specified arc. -/
theorem Testable.closed (ha : Testable A) (hU : Generated X U)
    (hz : Along U v z S) {u : ℝ → ℝ} (hu : Continuous u) (hs : ∀ t, u t ∈ S)
    (hc : 0 ≤ C) : IsClosed {t | ‖A (z (u t))‖ ≤ C} := by
  have he : {t | ‖A (z (u t))‖ ≤ C} =
      ⋂ w : D, {t | ‖⟪w, A (z (u t))⟫‖ ≤ ‖w‖ * C} := by
    ext t
    simp only [mem_ofPred_eq, weak_iff _ hc, mem_iInter]
  rw [he]
  refine isClosed_iInter fun w => ?_
  obtain ⟨p,hp⟩ := ha w
  have hi : (fun t => ⟪w, A (z (u t))⟫) =
      fun t => ⟪(p : Completion D), U (u t) v⟫ := by
    funext t
    rw [hp, ← hz _ (hs t), Completion.inner_coe]
  have hcont : Continuous (fun t => ⟪w, A (z (u t))⟫) := by
    rw [hi]
    exact continuous_const.inner ((hU.on_domain v).comp hu)
  exact isClosed_le hcont.norm continuous_const

end Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit
