/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.ClosedGenerator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Number inputs in the full closed operator domain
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
variable {p x' : Hilbert 1}
local notation "P₁" => Coupled.Schrodinger.momentum (M := 1) 0


/-- A normalized number input in the ambient Hilbert space.
The equation is imposed in the closed harmonic graph, with
no regularity assumption on the vector. -/
def Level (m : ℕ) (z : Hilbert 1) :=
  ‖z‖ = 1 ∧ Applied 1 z (((2*(m:ℝ)+1:ℝ):ℂ) • z)

/-- A smooth eigenvector gives an ambient number input. -/
theorem Number.level (h : Number m f) : Level m (inclusion 1 f) := by
  refine ⟨h.norm,?_⟩
  simpa only [h.2,map_smul] using domain 1 f

/-- Ambient eigenvectors have zero amplitudes at every other
energy, by the weak equation. -/
theorem Level.orthogonal (h : Level m z) (hn : n ≠ m) :
    inner ℂ (inclusion 1 (mode n)) z = 0 := by
  have he := h.2 (mode n)
  rw [inner_smul_left,Complex.conj_ofReal,(number_mode n).2,map_smul,inner_smul_right] at he
  rw [← inner_conj_symm (inclusion 1 (mode n)) z,map_eq_zero]
  by_contra hh
  have hw := Complex.ofReal_injective (mul_right_cancel₀ hh he)
  exact hn (Nat.cast_injective (R := ℝ) (by linarith))

/-- Every number eigenspace in L² is one-dimensional, with
the corresponding normalized Hermite function as generator. -/
theorem Level.single (h : Level m z) :
    z = inner ℂ (inclusion 1 (mode m)) z • inclusion 1 (mode m) := by
  refine (expansion z).tsum_eq.symm.trans (tsum_eq_single m ?_)
  intro j hj
  rw [h.orthogonal hj,zero_smul]

/-- In particular all normalized ambient number vectors
admit actual Schwartz representatives satisfying the equation. -/
theorem Level.smooth (h : Level m z) :
    ∃ f : Wave 1, Number m f ∧ inclusion 1 f = z := by
  let f := inner ℂ (inclusion 1 (mode m)) z • mode m
  have he : inclusion 1 f = z := by unfold f; rw [map_smul]; exact h.single.symm
  refine ⟨f,⟨by rw [norm_wave,he,h.1],?_⟩,he⟩
  unfold f
  rw [map_smul,(number_mode m).2,smul_comm]

/-- The graph definition of a level agrees with the familiar
smooth vector description. -/
theorem level_iff : Level m z ↔ ∃ f : Wave 1, Number m f ∧ inclusion 1 f = z := by
  refine ⟨Level.smooth,?_⟩
  rintro ⟨f,hf,rfl⟩
  exact hf.level

end Population

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
