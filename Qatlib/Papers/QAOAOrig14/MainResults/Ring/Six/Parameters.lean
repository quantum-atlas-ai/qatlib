/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Six.Evolution
public import Qatlib.Papers.QAOAOrig14.MainResults.Optimization.Maximum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Feasible depth-two angles and their exact phases

Take the cost vector (π−2θ, θ) and the mixer vector
(θ/2, π/2−θ). After removing a common phase from each gate
all three score classes and all three mixer eigenspaces use
only nonnegative powers of exp(−2iθ).
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Six

open Real Matrix
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

/-- The two mixer angles in execution order. -/
def beta (θ : ℝ) : Fin 2 → ℝ := ![θ/2, π/2-θ]

/-- The two cost angles in execution order. -/
def gamma (θ : ℝ) : Fin 2 → ℝ := ![π-2*θ, θ]

/-- A root in the given interval supplies an admissible angle pair. -/
theorem allowed {θ : ℝ} (h : θ ∈ Set.Icc (π/4) (π/2)) :
    (beta θ,gamma θ) ∈ Optimization.box 2 := by
  change ((∀ i, 0 ≤ beta θ i) ∧ (∀ i, 0 ≤ gamma θ i)) ∧
    (∀ i, beta θ i ≤ π) ∧ ∀ i, gamma θ i ≤ 2*π
  obtain ⟨hl,hu⟩ := h
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> intro i <;> fin_cases i <;>
    norm_num [beta,gamma] <;> linarith only [hl,hu,pi_pos]

/-- The three relative phases of the first cost gate. -/
theorem cost_first (θ : ℝ) (v : Row) :
    evolve (π-2*θ) (driver objective) *ᵥ expand v =
      phase (5*(π-2*θ)) • expand (drive (phase (2*θ)^4) (phase (2*θ)^2) 1 v) := by
  apply driver_action
  · rw [phase_pow,phase_add]
    apply phase_turn _ _ (-2)
    push_cast
    ring
  · rw [phase_pow,phase_add]
    apply phase_turn _ _ (-1)
    push_cast
    ring
  · rw [mul_one]

/-- Eigenphases of the first mixer. -/
theorem mixer_first (θ : ℝ) (v : Row) :
    evolve (θ/2) (mixer (Fin 6)) *ᵥ expand v =
      phase (-θ) • expand (mix (phase (2*θ)^2) (phase (2*θ)) 1 v) := by
  apply mixer_action
  · rw [phase_pow,phase_add]
    congr 1
    push_cast
    ring
  · rw [phase_add]
    congr 1
    ring
  · rw [mul_one]
    congr 1
    ring

/-- The three relative phases of the second cost gate. -/
theorem cost_second (θ : ℝ) (v : Row) :
    evolve θ (driver objective) *ᵥ expand v =
      phase θ • expand (drive 1 (phase (2*θ)) (phase (2*θ)^2) v) := by
  apply driver_action
  · rw [mul_one]
  · rw [phase_add]
    congr 1
    ring
  · rw [phase_pow,phase_add]
    congr 1
    push_cast
    ring

/-- Eigenphases of the second mixer. -/
theorem mixer_second (θ : ℝ) (v : Row) :
    evolve (π/2-θ) (mixer (Fin 6)) *ᵥ expand v =
      phase (3*(π-2*θ)) • expand (mix 1 (phase (2*θ)^2) (phase (2*θ)^4) v) := by
  apply mixer_action
  · rw [mul_one]
    congr 1
    ring
  · rw [phase_pow,phase_add]
    apply phase_turn _ _ (-1)
    push_cast
    ring
  · rw [phase_pow,phase_add]
    apply phase_turn _ _ (-2)
    push_cast
    ring

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Six
