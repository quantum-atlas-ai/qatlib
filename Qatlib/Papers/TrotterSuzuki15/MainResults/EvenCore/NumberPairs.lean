/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.NumberBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Orthogonality and physical occupation bounds for the Gaussian ladder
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


/-- Distinct oscillator energies are orthogonal in the one-mode
realization, with no assumption on the phases of the waves. -/
theorem Number.orthogonal (hf : Number m f) (hg : Number n g) (hm : m ≠ n) :
    inner ℂ f g = 0 := by
  have h : inner ℂ (energyOp 1 f) g = inner ℂ f (energyOp 1 g) := energy_symmetric 1 f g
  rw [hf.2,hg.2,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at h
  by_contra hh
  have he := Complex.ofReal_injective (mul_right_cancel₀ hh h)
  exact hm (Nat.cast_injective (R := ℝ) (by linarith))

/-- Orthonormality on the dense smooth domain. -/
theorem orthonormal_mode : Orthonormal ℂ mode :=
  ⟨fun i => (number_mode i).1,fun i j h =>
    (number_mode i).orthogonal (number_mode j) h⟩

/-- Every choice of one normalized number vector per level
is automatically an orthonormal family in physical L². -/
theorem modes_of_number {φ : ℕ → Wave 1} (h : ∀ n, Number n (φ n)) : Modes φ :=
  ⟨⟨fun i => (h i).norm,fun i j he => (h i).orthogonal (h j) he⟩,h⟩

/-- The actual normalized Hermite family can be used in the
occupation estimates. -/
theorem physical_modes : Modes mode := modes_of_number number_mode

/-- The tail estimate now has concrete inputs and concrete
measurements for every even degree. -/
theorem fixed_probability (hd : 0 < d) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (m n : ℕ) (t : ℝ), K*((m:ℝ)+1)^d ≤ (n : ℝ) →
      tail mode n (evolution d t (inclusion 1 (mode m))) ≤ ε := by
  obtain ⟨K,hK,h⟩ := uniform_tail hd hε
  exact ⟨K,hK,fun m n t => h m _ (number_mode m) t _ physical_modes n⟩

end Population

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
