/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.SupportInterval
public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.ApproximateOrbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Positive tolerance and exact occupation support on physical trajectories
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


/-- A nonzero state on a nondegenerate interval admits
arbitrarily good uniform finite cutoffs, yet no exact finite
cutoff, even for a single fixed realization. -/
theorem distinction (hq : 2 < q) (h : Solves (generators q).sum U) (ht : 0 < t)
    (hn : ‖z‖ = 1) :
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ s ∈ Icc 0 t, tail mode (n+1) (U s z) ≤ ε^2) ∧
    ∀ n : ℕ, ∃ s ∈ Icc 0 t, 0 < tail mode (n+1) (U s z) := by
  constructor
  · intro ε he
    obtain ⟨N,hN⟩ := approximate h hn.le he t
    exact ⟨N,fun n hle => (orbit_iff hn.le he.le).mp (hN n hle)⟩
  intro n
  by_contra! hh
  have hz : LowOrbit U z n t 0 := by
    apply (orbit_iff hn.le le_rfl).mpr
    simpa only [zero_pow (by decide : 2 ≠ 0)] using hh
  rw [impossible hq h ht hz,norm_zero] at hn
  exact zero_ne_one hn

/-- A concrete example with no assumption about existence
of the unitary group. Even the quartic evolution of the
vacuum fails the exact-support condition at every cutoff. -/
theorem quartic (ht : 0 < t) :
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ s ∈ Icc 0 t, tail mode (n+1) (evolution 2 s (inclusion 1 (mode 0))) ≤ ε^2) ∧
    ∀ n : ℕ, ∃ s ∈ Icc 0 t, 0 < tail mode (n+1) (evolution 2 s (inclusion 1 (mode 0))) :=
  distinction (q := 2*2) (by decide) (solves 2) ht (number_mode 0).norm

/-- The compactness argument permits the cutoff to depend
on any strictly positive requested error profile. -/
theorem profile (h : Solves (generators q).sum U) (hz : ‖z‖ ≤ 1)
    (t : ℝ) (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) :
    ∃ N : ℕ → ℕ, ∀ n, ∀ m ≥ N n, LowOrbit U z m t (δ n) :=
  ⟨fun n => (approximate h hz (hδ n) t).choose,fun n => (approximate h hz (hδ n) t).choose_spec⟩

end Support

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
