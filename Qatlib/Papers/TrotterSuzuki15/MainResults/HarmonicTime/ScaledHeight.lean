/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime.Shortcut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A failure on the two physically normalized active terms
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime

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
open EvenCore.Population
open scoped Real
namespace Height
local notation "X₁" => Coupled.Schrodinger.position (M := 1) 0
local notation "P₁" => Coupled.Schrodinger.momentum (M := 1) 0
local notation "D₁" => Coupled.Schrodinger.derivative (M := 1) 0
variable {f g : Wave 1}

/-- The maximum fails even on the two active directions,
with the actual coefficients −i/2. -/
theorem active_scaled : Misses (generators 2) 2 := by
  obtain ⟨f,a,b,hf,hn,T,hT,h⟩ := active
  let c : ℂ := -1/2
  let xs := [positionTerm,momentumTerm]
  have he (A : Operator (Wave 1)) : A ∈ xs → c • A ∈ generators 2 := by
    intro ha
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · rw [generators,positionTerm,← mul_smul,show c * Complex.I = -Complex.I/2 by unfold c;ring,
        pow_two]
      exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
    rw [generators,momentumTerm,← mul_smul,show c * Complex.I = -Complex.I/2 by unfold c;ring,
      Coupled.square]
    exact List.mem_cons_self
  refine ⟨f,a,b,hf,hn,c • T,he T hT,?_⟩
  have hl (j : ℕ) (hj : j ≤ 2) (A : Operator (Wave 1)) (ha : A ∈ xs) :
      ‖(c • A) (mode j)‖ < ‖(c • T) f‖ := by
    rw [LinearMap.smul_apply,LinearMap.smul_apply,norm_smul,norm_smul]
    exact mul_lt_mul_of_pos_left (h j hj _ ha) (norm_pos_iff.mpr (by unfold c; norm_num))
  intro j hj S hs
  simp only [generators,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl
  · have hh := hl j hj momentumTerm (by simp [xs])
    rw [momentumTerm,← mul_smul,show c * Complex.I = -Complex.I/2 by unfold c;ring] at hh
    exact hh
  have hh := hl j hj positionTerm (by simp [xs])
  rw [positionTerm,← mul_smul,show c * Complex.I = -Complex.I/2 by unfold c;ring] at hh
  rw [pow_two]
  exact hh


end Height

end Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime
