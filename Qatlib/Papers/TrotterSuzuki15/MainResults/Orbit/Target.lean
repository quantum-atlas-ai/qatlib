/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Ambient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Differentiation along a single physical target path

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

/-- Only the given target trajectory is required to stay in the
algebraic domain. The individual physical pulses act on its completion. -/
def Along (U : ℝ → Gate (Completion D)) (v : D) (z : ℝ → D) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, (z t : Completion D) = U t v

/-- The domain derivative of a physical group at arbitrary real time,
with the generator on the initial vector. -/
theorem velocity (hU : Generated X U) (v : D) (t : ℝ) :
    HasDerivAt (fun s => U s (v : Completion D)) (U t (X v)) t := by
  have hd := ((U t).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
    ).hasFDerivAt.comp_hasDerivAt 0 (hU.origin v)
  change HasDerivAt (fun s => U t (U s (v : Completion D))) (U t (X v)) 0 at hd
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
  simpa only [zero_add, ← hU.add, hU.zero] using! hd

/-- Strong velocity at a point of the specified path, with the
generator on the current state. Membership elsewhere is irrelevant. -/
theorem along_velocity {S : Set ℝ} (hU : Generated X U) (hz : Along U v z S) (ht : t ∈ S) :
    HasDerivAt (fun s => U s (v : Completion D)) (X (z t) : Completion D) t := by
  have h₀ := hU.origin (z t)
  rw [hasDerivAt_iff_tendsto_slope_zero] at h₀ ⊢
  simpa only [zero_add, hz t ht, hU.zero, ← hU.add, add_comm t] using h₀

/-- Skew pairing between a translated test and a domain vector. -/
theorem translated_skew (hU : Generated X U) (v w : D) (h : ℝ) :
    ⟪U h (X w), (v : Completion D)⟫ = -⟪U h w, (X v : Completion D)⟫ := by
  have hh : HasDerivAt (fun s => U (h+s) (w : Completion D)) (U h (X w)) 0 := by
    simpa [Function.comp_def] using! (velocity hU w (h+0)).scomp 0 ((hasDerivAt_id' (0:ℝ)).const_add h)
  have he := hh.inner ℂ (hU.origin v)
  have hc : (fun s => ⟪U (h+s) (w : Completion D), U s (v : Completion D)⟫) =
      fun _ => ⟪U h w, (v : Completion D)⟫ := by
    funext s
    rw [add_comm h, hU.add, LinearIsometryEquiv.inner_map_map]
  rw [hc, add_zero, hU.zero] at he
  exact eq_neg_of_add_eq_zero_right (he.unique (hasDerivAt_const 0 _))

/-- The algebraic generator on the domain is skew even if the group
does not preserve that domain. -/
theorem skew (hU : Generated X U) : Skew X := by
  intro w v
  have hh := translated_skew hU v w 0
  simp only [hU.zero, Completion.inner_coe] at hh
  exact neg_eq_iff_eq_neg.mp hh.symm

end Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit
