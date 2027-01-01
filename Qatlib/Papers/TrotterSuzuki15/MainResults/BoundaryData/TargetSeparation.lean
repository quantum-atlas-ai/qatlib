/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.Interpretation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Separating the quantifiers on physical target realizations
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}
open EvenCore
variable {q : ℕ} {z : Hilbert 1}


namespace Support
open EvenCore.Population
variable {f g : Wave 1}
local notation "X₁" => Coupled.Schrodinger.position (M := 1) 0
local notation "P₁" => Coupled.Schrodinger.momentum (M := 1) 0


variable {V : ℝ → Gate (Hilbert 1)}

/-- Equality on the normalized Hermite ladder determines an
ambient unitary, by unconditional convergence of the expansion. -/
theorem same_on_modes {G H : Gate (Hilbert 1)}
    (h : ∀ j, G (inclusion 1 (mode j)) = H (inclusion 1 (mode j))) : G = H := by
  apply LinearIsometryEquiv.ext
  intro z
  have hg := (expansion z).mapL G.toContinuousLinearEquiv.toContinuousLinearMap
  have hh := (expansion z).mapL H.toContinuousLinearEquiv.toContinuousLinearMap
  apply hg.unique
  refine hh.congr_fun fun j => ?_
  change G (_ • inclusion 1 (mode j)) = H (_ • inclusion 1 (mode j))
  rw [map_smul,map_smul,h]

/-- Agreement on all forward times forces agreement also at
negative times by the group law. -/
theorem same_forward (hu : Solves (generators q).sum U) (hv : Solves (generators q).sum V)
    (h : ∀ t : ℝ, 0 < t → U t = V t) : U = V := by
  funext s
  rcases lt_trichotomy s 0 with hs|rfl|hs
  · apply LinearIsometryEquiv.ext
    intro z
    apply (U (-s)).injective
    rw [← hu.2.1,neg_add_cancel,hu.1,h _ (neg_pos.mpr hs),← hv.2.1,neg_add_cancel,hv.1]
  · exact LinearIsometryEquiv.ext fun z => (hu.1 z).trans (hv.1 z).symm
  exact h _ hs

/-- Distinct physical realizations can be separated at one
positive time on one exact number input. -/
theorem separated (hu : Solves (generators q).sum U) (hv : Solves (generators q).sum V)
    (hne : U ≠ V) :
    ∃ (m : ℕ) (t : ℝ), 0 < t ∧ U t (inclusion 1 (mode m)) ≠ V t (inclusion 1 (mode m)) := by
  by_contra! h
  exact hne (same_forward hu hv fun t ht => same_on_modes fun j => h j t ht)

/-- Two different realizations with a common derivative on
Schwartz tests cannot share a single successful state output.
Both trajectories admit the same arbitrarily accurate finite
occupation cutoff. -/
theorem no_common_output (hu : Solves (generators q).sum U) (hv : Solves (generators q).sum V)
    (hne : U ≠ V) :
    ∃ (m : ℕ) (t η : ℝ), 0 < t ∧ 0 < η ∧
      let z := inclusion 1 (mode m)
      (∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, LowOrbit U z n t δ ∧ LowOrbit V z n t δ) ∧
      ∀ w : Hilbert 1, η < ‖U t z - w‖ ∨ η < ‖V t z - w‖ := by
  obtain ⟨m,t,ht,he⟩ := separated hu hv hne
  let z := inclusion 1 (mode m)
  let η := dist (U t z) (V t z)/3
  have hh : 0 < dist (U t z) (V t z) := dist_pos.mpr he
  refine ⟨m,t,η,ht,by unfold η;positivity,?_,?_⟩
  · intro δ hδ
    obtain ⟨a,ha⟩ := approximate hu (number_mode m).norm.le hδ t
    obtain ⟨b,hb⟩ := approximate hv (number_mode m).norm.le hδ t
    exact ⟨max a b,fun n hn => ⟨ha n ((le_max_left _ _).trans hn),hb n ((le_max_right _ _).trans hn)⟩⟩
  intro w
  have h := dist_triangle_right (U t z) (V t z) w
  rw [← dist_eq_norm,← dist_eq_norm]
  by_contra! he
  unfold η at he
  linarith [he.1,he.2]

end Support

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
