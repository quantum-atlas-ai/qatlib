/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.JeronimoShad26.MainResults.FiniteMinimax
import Qatlib.Papers.JeronimoShad26.MainResults.TraceNet
import Mathlib.Tactic

/-!
# Finite minimax and trace-net consumers

The minimax game has two opposing affine losses on a real interval. The quantum
examples use distinct basis states of a qubit and a two-outcome projective
measurement of the first register.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.JeronimoShadowNetRegression

open Matrix
open Qatlib.Papers.JeronimoShad26.MainResults.SourceModel
open Qatlib.Papers.JeronimoShad26.MainResults.FiniteMinimax
open Qatlib.Papers.JeronimoShad26.MainResults.TraceNet
open scoped BigOperators ComplexOrder

/-- Two opposing affine losses on the unit interval. -/
private noncomputable def loss (i : Fin 2) : ℝ →ᵃ[ℝ] ℝ :=
  if i = 0 then AffineMap.id ℝ ℝ else AffineMap.const ℝ ℝ 1 - AffineMap.id ℝ ℝ

/-- Both loss functions are continuous on the strategy interval. -/
private theorem loss_continuous (i : Fin 2) :
    ContinuousOn (loss i) (Set.Icc 0 1) := by
  fin_cases i
  · exact continuous_id.continuousOn
  · exact (continuous_const.sub continuous_id).continuousOn

example : ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ p : Fin 2 → ℝ,
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
    ∀ y ∈ Set.Icc (0 : ℝ) 1,
      Finset.univ.sup' Finset.univ_nonempty (fun i => loss i x) ≤ ∑ i, p i * loss i y :=
  exists_finite_minimax (convex_Icc 0 1) isCompact_Icc ⟨0, by norm_num⟩ loss loss_continuous

example : ∃ x ∈ Set.Icc (0 : ℝ) 1, ∀ i, loss i x ≤ 1 / 2 := by
  apply exists_uniform_response (convex_Icc 0 1) isCompact_Icc ⟨0, by norm_num⟩ loss loss_continuous
  intro p _ hp
  refine ⟨1 / 2, by norm_num, ?_⟩
  have h (i : Fin 2) : loss i (1 / 2) = 1 / 2 := by fin_cases i <;> norm_num [loss]
  simp_rw [h]
  rw [← Finset.sum_mul, hp, one_mul]

/-- The computational-basis projector for one of the two qubit basis vectors. -/
private noncomputable def basisProjector (b : Fin 2) : Op 2 :=
  diagonal (fun i => if i = b then 1 else 0)

/-- A computational-basis projector is a normalized qubit state. -/
private theorem basis_density (b : Fin 2) : IsDensityOn (basisProjector b) := by
  refine ⟨PosSemidef.diagonal (fun i => by split <;> simp), ?_⟩
  simp [basisProjector, trace_diagonal]

/-- Each qubit basis projector and its complement are positive semidefinite. -/
private theorem basis_effect (b : Fin 2) : IsEffectOn (basisProjector b) := by
  refine ⟨(basis_density b).1, ?_⟩
  rw [basisProjector, ← diagonal_one, diagonal_sub]
  exact PosSemidef.diagonal (fun i => by split <;> simp)

example : basisProjector 0 ≠ basisProjector 1 := by
  intro h
  have h00 := congrArg (fun A : Op 2 => A 0 0) h
  norm_num [basisProjector] at h00

/-- The two-copy measurement returns the computational-basis value of the first qubit. -/
private noncomputable def firstQubit : Povm (Fin 2) (Reg 2 2) where
  effect b := diagonal (fun i => if i 0 = b then 1 else 0)
  effect_pos b := PosSemidef.diagonal (fun i => by split <;> simp)
  effect_total := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [Matrix.sum_apply]
    · simp [Matrix.sum_apply, h]

example : |bornOn (basisProjector 0) (basisProjector 0) -
    bornOn (basisProjector 0) (basisProjector 1)| ≤
    traceDistOn (basisProjector 0) (basisProjector 1) :=
  effect_expectation_sub_le_traceDist (basis_effect 0) (basis_density 0) (basis_density 1)

example : traceDistOn (tensorPower (basisProjector 0) 2) (tensorPower (basisProjector 1) 2) ≤
    2 * traceDistOn (basisProjector 0) (basisProjector 1) :=
  tensorPower_traceDist_le (basis_density 0) (basis_density 1) 2

example : |(∑ o ∈ ({0} : Finset (Fin 2)),
        bornOn (firstQubit.effect o) (tensorPower (basisProjector 0) 2)) -
      (∑ o ∈ ({0} : Finset (Fin 2)),
        bornOn (firstQubit.effect o) (tensorPower (basisProjector 1) 2))| ≤
    2 * traceDistOn (basisProjector 0) (basisProjector 1) :=
  collective_event_sub_le firstQubit {0} (basis_density 0) (basis_density 1)

/-- The same projective measurement whose one-coordinate grid output is zero or one. -/
private noncomputable def firstQubitGrid : Povm (Fin 1 → Fin 2) (Reg 2 2) where
  effect z := firstQubit.effect (z 0)
  effect_pos z := firstQubit.effect_pos (z 0)
  effect_total :=
    (Equiv.funUnique (Fin 1) (Fin 2)).sum_comp firstQubit.effect |>.trans firstQubit.effect_total

example (F : Finset (Op 2)) (hF : ∀ σ ∈ F, IsDensityOn σ)
    (hnet : ∀ ρ, IsDensityOn ρ → ∃ σ ∈ F, traceDistOn ρ σ ≤ 1 / 8)
    (hbound : ∀ σ ∈ F, gridFailMass firstQubitGrid (fun _ => basisProjector 1) σ (1 / 2) ≤ 1 / 2) :
    gridFailMass firstQubitGrid (fun _ => basisProjector 1) (basisProjector 0) (5 / 8) ≤ 3 / 4 :=
  grid_failure_le_of_trace_net firstQubitGrid (fun _ => basisProjector 1) (fun _ => basis_effect 1)
    (by norm_num) (by norm_num) F hF hnet hbound _ (basis_density 0)

#print axioms exists_finite_minimax
#print axioms exists_uniform_response
#print axioms effect_expectation_sub_le_traceDist
#print axioms tensorPower_traceDist_le
#print axioms collective_event_sub_le
#print axioms grid_failure_le_of_trace_net

end QatlibTests.JeronimoShadowNetRegression
