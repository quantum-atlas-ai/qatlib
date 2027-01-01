/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime.Mixtures
public import Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime.Table
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Why a maximum on individual number states does not control a superposition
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

/-- Failure of the basis-vector maximum on one normalized
input supported on levels zero and m. It is enough that a
single generator exceeds every one of the proposed bounds. -/
def Misses (F : List (Operator (Wave 1))) (m : ℕ) :=
  ∃ (f : Wave 1) (a b : ℂ), f = a • mode m + b • mode 0 ∧ ‖f‖ = 1 ∧
    ∃ T ∈ F, ∀ j : ℕ, j ≤ m → ∀ S ∈ F, ‖S (mode j)‖ < ‖T f‖

/-- The position and momentum square readings already fail
at cutoff two, with squared norms 121/12 versus at most 39/4. -/
theorem active : Misses [positionTerm,momentumTerm] 2 := by
  obtain ⟨c,hc⟩ := proportional 2
  let a := (‖evenPair‖:ℂ)⁻¹
  refine ⟨unitWave evenPair,a*c,a,?_,unit_length ?_,positionTerm,by simp,?_⟩
  · change a • _ = _
    rw [evenPair,hc,show rung 0 = mode 0 by rfl,smul_add,mul_smul]
  · intro he
    have hh := even_size
    rw [he,norm_zero] at hh
    norm_num at hh
  intro j hj S hS
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),measured.1]
  have hh : (6*(j:ℝ)*(j+1)+3)/4 < 121/12 := by
    interval_cases j <;> norm_num
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hS
  rcases hS with rfl|rfl
  · rw [position_levels (by omega)]
    exact hh
  rw [momentum_levels (by omega)]
  exact hh

/-- Including the anticommutator in the maximum still fails.
At cutoff four the measured square is 16322/385, greater
than every individual basis-vector square, whose maximum is 42. -/
theorem full : Misses [positionTerm,momentumTerm,mixedTerm] 4 := by
  obtain ⟨c,hc⟩ := proportional 4
  let a := (‖spacedPair‖:ℂ)⁻¹
  refine ⟨unitWave spacedPair,a*c,-a,?_,unit_length ?_,mixedTerm,by simp,?_⟩
  · change a • _ = _
    rw [spacedPair,hc,show rung 0 = mode 0 by rfl,smul_sub,mul_smul,neg_smul,sub_eq_add_neg]
  · intro he
    have hh := spaced_size
    rw [he,norm_zero] at hh
    norm_num at hh
  intro j hj S hS
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),measured.2]
  have hh : (6*(j:ℝ)*(j+1)+3)/4 < 16322/385 := by
    interval_cases j <;> norm_num
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hS
  rcases hS with rfl|rfl|rfl
  · rw [position_levels hj]
    exact hh
  · rw [momentum_levels hj]
    exact hh
  rw [mixed_levels hj]
  interval_cases j <;> norm_num


end Height

end Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime
