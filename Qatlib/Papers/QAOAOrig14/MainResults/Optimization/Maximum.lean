/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Sensitivity.Smooth
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Attainment of the original finite-depth maximum

Use the closed box stated in Eq. (8) of arXiv:1411.4028v1. The first
component below is the mixer vector and the second is the cost vector.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] {p : ℕ}

namespace Optimization

variable (C : Clauses V I)

/-- An ordered pair of mixer and cost angle vectors. -/
abbrev Angles (p : ℕ) := (Fin p → ℝ) × (Fin p → ℝ)

/-- Allowed box for the original Boolean-clause algorithm. -/
def box (p : ℕ) : Set (Angles p) :=
  Set.Icc 0 (fun _ => Real.pi,fun _ => 2 * Real.pi)

/-- The objective on the finite-dimensional optimization domain. -/
def objective (a : Angles p) := C.mean a.1 a.2

/-- Equation (8). Compactness will show that the supremum is attained. -/
def maximum (p : ℕ) := sSup (objective C '' box p)

/-- The admissible angles include zero at every depth. -/
theorem zero_in_box : (0 : Angles p) ∈ box p :=
  ⟨le_rfl,fun _ => Real.pi_pos.le,fun _ => mul_nonneg (by norm_num) Real.pi_pos.le⟩

/-- Joint continuity of the physical objective on the whole angle space. -/
theorem continuous_objective : Continuous (objective C (p := p)) :=
  (Sensitivity.mean_diff C differentiable_fst differentiable_snd).continuous

/-- A maximizer exists in the actual closed box. -/
theorem maximum_attained (p : ℕ) :
    IsGreatest (objective C '' box p) (maximum C p) := by
  obtain ⟨a,ha,h⟩ := (isCompact_Icc : IsCompact (box p)).exists_isMaxOn
    ⟨0,zero_in_box⟩ (continuous_objective C).continuousOn
  have hm : IsGreatest (objective C '' box p) (objective C a) := by
    refine ⟨⟨a,ha,rfl⟩,?_⟩
    rintro _ ⟨b,hb,rfl⟩
    exact h hb
  rw [maximum,hm.csSup_eq]
  exact hm

/-- Every allowed vector is bounded by the attained maximum. -/
theorem le_maximum {a : Angles p} (ha : a ∈ box p) :
    objective C a ≤ maximum C p :=
  (maximum_attained C p).2 ⟨a,ha,rfl⟩

/-- All optima are bounded independently of the depth. -/
theorem maximum_range (p : ℕ) : maximum C p ∈ Set.Icc (0:ℝ) (Fintype.card I) := by
  obtain ⟨a,_,he⟩ := (maximum_attained C p).1
  rw [← he]
  exact C.mean_range _ _

end Optimization

end Qatlib.Papers.QAOAOrig14.MainResults
