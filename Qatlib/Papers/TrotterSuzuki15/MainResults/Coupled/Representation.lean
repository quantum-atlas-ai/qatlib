/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Fourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The physical CCR representation supplies every required summand group
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Schrodinger
open UniformSpace (Completion)
open MeasureTheory
variable {M : ℕ}

/-- A real rescaling in the transformed position variable
determines an actual group for the original operator. -/
theorem inverse_frame {X Y : Operator (Wave M)} (k : ℝ)
    (h : ∀ v, transform M (X v) = k • Y (transform M v))
    (hg : ∃ g : Flow (Wave M), g.gen = Y) :
    ∃ g : Flow (Wave M), g.gen = X := by
  obtain ⟨g,rfl⟩ := hg
  have he (v : Wave M) : (transform M).symm ((g.scale k).gen v) =
      X ((transform M).symm v) := by
    apply (transform M).injective
    rw [LinearIsometryEquiv.apply_symm_apply,h,LinearIsometryEquiv.apply_symm_apply]
    rfl
  exact ⟨inFrame (g.scale k) (transform M).symm X he,rfl⟩

/-- The linear momentum observable is symmetric by the physical
Fourier realization of its generated group. -/
theorem momentum_skew (i : Fin M) : Skew (Complex.I • momentum i) := by
  have he (v : Wave M) : transform M ((Complex.I • momentum i) v) =
      (2*Real.pi : ℝ) • (Complex.I • position i) (transform M v) := by
    rw [LinearMap.smul_apply,map_smul,transform_momentum,LinearMap.smul_apply,
      ← Complex.coe_smul,smul_comm]
  obtain ⟨g,hg⟩ := inverse_frame _ he
    ⟨potentialFlow (coordinate i) (coordinate i).hasTemperateGrowth,rfl⟩
  rw [← hg]
  exact g.skew

/-- A physical group of the kinetic generator −ipⱼ²/2,
including the Fourier normalization in the scaled duration. -/
theorem kinetic_group (i : Fin M) :
    ∃ g : Flow (Wave M), g.gen = square (momentum i) :=
  inverse_frame ((2*Real.pi)^2) (transform_square i)
    (square_flow (coordinate i).hasTemperateGrowth)

/-- The concrete position and momentum operators realize all
canonical commutators and skew pairings on Schwartz space. -/
theorem canonical (M : ℕ) : Canonical (position (M := M)) momentum where
  position i := (potentialFlow (coordinate i) (coordinate i).hasTemperateGrowth).skew
  momentum := momentum_skew
  xx := positions_commute
  pp := momenta_commute
  xp := canonical_bracket

/-- All primitive pulse generators of the physical coupled
oscillator have invariant domain actions with strong derivatives.
This includes every kinetic, harmonic and cross term. -/
theorem available (M : ℕ) : Available (primitive (position (M := M)) momentum) := by
  intro X h
  rcases h with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,j,_,rfl⟩
  · exact square_flow (coordinate i).hasTemperateGrowth
  · exact kinetic_group i
  exact product_flow (coordinate i).hasTemperateGrowth (coordinate j).hasTemperateGrowth

end Schrodinger

end Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled
