/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Optimization.Maximum
import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

/-!
# Depth monotonicity for the actual maximizing angles

Equation (9) includes the angle constraints. Pad the circuit itself
and keep a separate upper bound by the best classical string. This
also establishes existence of the limit on the left of Eq. (10).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] {p : ℕ}

open Filter Topology
namespace Optimization

variable (C : Clauses V I)

/-- Prefix the time sequence with two zero angles. -/
def extend (a : Angles p) : Angles (p+1) :=
  (Fin.cons 0 a.1,Fin.cons 0 a.2)

/-- Padding respects the two different parameter intervals. -/
theorem extend_box {a : Angles p} (ha : a ∈ box p) : extend a ∈ box (p+1) := by
  rcases ha with ⟨⟨hb,hg⟩,hb',hg'⟩
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact le_rfl
    | succ j => exact hb j
  · intro i
    cases i using Fin.cases with
    | zero => exact le_rfl
    | succ j => exact hg j
  · intro i
    cases i using Fin.cases with
    | zero => exact Real.pi_pos.le
    | succ j => exact hb' j
  · intro i
    cases i using Fin.cases with
    | zero => exact mul_nonneg (by norm_num) Real.pi_pos.le
    | succ j => exact hg' j

/-- The full circuit matrices agree, not just their objective values. -/
theorem extend_circuit (a : Angles p) :
    circuit (p+1) (extend a).1 (extend a).2 C.cost = circuit p a.1 a.2 C.cost := by
  rw [circuit]
  simp [extend,step,evolve,NormedSpace.exp_zero]

/-- Zero padding preserves the measured objective. -/
theorem extend_objective (a : Angles p) :
    objective C (extend a) = objective C a := by
  simp only [objective,Clauses.mean,probability,state,extend_circuit]

/-- Equation (9) on the entire Boolean-clause model, with both maxima
attained on the paper's original angle boxes. -/
theorem depth_monotone : Monotone (maximum C) := by
  apply monotone_nat_of_le_succ
  intro p
  obtain ⟨a,ha,he⟩ := (maximum_attained C p).1
  rw [← he,← extend_objective C]
  exact le_maximum C (extend_box ha)

/-- The largest score attained by a classical bit string. -/
def best : ℝ := Finset.univ.sup' Finset.univ_nonempty C.cost

/-- The quantum mean at any depth cannot exceed the classical optimum. -/
theorem objective_le_best (a : Angles p) : objective C a ≤ best C := by
  have hx (x : V → Bool) : C.cost x ≤ best C := Finset.le_sup' C.cost (Finset.mem_univ x)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
    mul_le_mul_of_nonneg_left
      (hx x) (probability_nonneg a.1 a.2 C.cost x))
  rw [← Finset.sum_mul,probability_total,one_mul] at h
  exact h

/-- Upper bound for the attained maxima. -/
theorem maximum_le_best (p : ℕ) : maximum C p ≤ best C := by
  obtain ⟨a,_,he⟩ := (maximum_attained C p).1
  rw [← he]
  exact objective_le_best C a

/-- The limit exists without a gap hypothesis or a prescribed schedule. -/
theorem depth_limit :
    Tendsto (maximum C) atTop (𝓝 (⨆ p, maximum C p)) ∧
      (⨆ p, maximum C p) ≤ best C := by
  have h : BddAbove (Set.range (maximum C)) :=
    ⟨best C,by rintro _ ⟨p,rfl⟩; exact maximum_le_best C p⟩
  exact ⟨tendsto_atTop_ciSup (depth_monotone C) h,ciSup_le (maximum_le_best C)⟩

end Optimization

end Qatlib.Papers.QAOAOrig14.MainResults
