/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Parseval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From occupation probabilities to the trajectory cutoff condition
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}


namespace Population
variable {u v w z : Hilbert 1}
variable {f g : Wave 1}
local notation "X₁" => Coupled.Schrodinger.position (M := 1) 0
local notation "D₁" => Coupled.Schrodinger.derivative (M := 1) 0


/-- Retaining levels 0 through n produces a low-energy input
of precisely the kind used in the product-formula estimates. -/
theorem retained_low (n : ℕ) (z : Hilbert 1) :
    Low Coupled.Schrodinger.position momentum n (retained (n+1) z) := by
  refine ⟨n+1,fun j => mode j.val,fun j => inner ℂ (inclusion 1 (mode j.val)) z,
    fun j _ => j.val,orthonormal_mode.comp Fin.val Fin.val_injective,?_,?_,?_⟩
  · exact fun j _ => Nat.le_of_lt_succ j.isLt
  · intro j i
    rw [Subsingleton.elim i 0,← harmonic_eq]
    exact (number_mode _).2
  rw [retained,← Fin.sum_univ_eq_sum_range]

/-- A bound on a measured occupation tail yields a near-low
input, with the square root conversion in the correct direction. -/
theorem near_of_tail (hz : ‖z‖ ≤ 1) (hε : 0 ≤ ε) (h : tail mode (n+1) z ≤ ε^2) :
    NearLow n ε z := by
  refine ⟨_,retained_low n z,(retained_le _ z).trans hz,?_⟩
  rw [dist_eq_norm,← sq_le_sq₀ (norm_nonneg _) hε,truncation]
  exact h

/-- On a physical number trajectory the projection at level
n has norm error bounded by the displayed inverse-cutoff term. -/
theorem state_error (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (f : Wave 1), Number m f → ∀ (t : ℝ) (n : ℕ),
      let z := evolution d t (inclusion 1 f)
      ‖z - inclusion 1 (retained n z)‖ ≤ C*((m:ℝ)+1)^d/(2*(n:ℝ)+1) := by
  obtain ⟨C,hC,h⟩ := probability hd
  refine ⟨C,hC,fun m f hf t n => ?_⟩
  dsimp only
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),truncation]
  exact h m f hf t mode physical_modes n

/-- For any real time interval this gives the full trajectory
condition at tolerance δ by a single explicit choice of n. -/
theorem orbit (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (f : Wave 1), Number m f →
      ∀ (t δ : ℝ) (n : ℕ), 0 < δ → C*((m:ℝ)+1)^d/δ ≤ (n : ℝ) →
      LowOrbit (evolution d) (inclusion 1 f) n t δ := by
  obtain ⟨C,hC,h⟩ := tolerance hd
  refine ⟨C,hC,fun m f hf t δ n hδ hn u _ => ?_⟩
  refine near_of_tail (by rw [LinearIsometryEquiv.norm_map,hf.norm]) hδ.le
    (h m f hf u mode physical_modes (n+1) δ hδ ?_)
  exact hn.trans (by exact_mod_cast Nat.le_succ n)

end Population

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
