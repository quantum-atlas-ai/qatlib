/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.NoisyCircuit22.MainResults.Fourier.NoiseTruncation
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.NormNum

open Finset
open Qatlib.Papers.NoisyCircuit22.MainResults.SourceModel
open Qatlib.Papers.NoisyCircuit22.MainResults.Fourier

namespace QatlibTests.NoisyCircuit22FourierTail

private noncomputable def average : Expectation Bool :=
  (1 / 2 : ℝ) • ((LinearMap.proj false : Expectation Bool) + LinearMap.proj true)

private noncomputable def coefficient (c s : Bool) (x : Fin 1 → Bool) : ℝ :=
  if s then if c = x 0 then 1 / 4 else -(1 / 4) else 1 / 2

private def weight (s : Bool) : ℕ := s.toNat

/-- The expectation is the arithmetic mean of the circuit values. -/
private theorem average_apply (g : Bool → ℝ) :
    average g = (1 / 2 : ℝ) * (g false + g true) := rfl

/-- Averaging the two equally likely circuits preserves nonnegativity. -/
private theorem average_positive : IsPositiveExpectation average := by
  intro g hg
  rw [average_apply]
  exact mul_nonneg (by norm_num) (add_nonneg (hg false) (hg true))

/-- The constant path and the signed path are orthogonal at each output. -/
private theorem coefficient_orthogonal (x : Fin 1 → Bool) :
    Orthogonality average (fun c s => coefficient c s x) := by
  intro s t hst
  cases s <;> cases t
  · exact (hst rfl).elim
  · cases hx : x 0 <;> norm_num [average_apply, coefficient, hx]
  · cases hx : x 0 <;> norm_num [average_apply, coefficient, hx]
  · exact (hst rfl).elim

/-- The signed path has the same squared coefficient at both outputs. -/
private theorem coefficient_symmetric (x : Fin 1 → Bool) (s : Bool) :
    average (fun c => coefficient c s x ^ 2) =
      average (fun c => coefficient c s (fun _ => false) ^ 2) := by
  cases s
  · rfl
  · cases hx : x 0 <;> norm_num [average_apply, coefficient, hx]

example :
    average (fun c => truncationError coefficient weight (1 / 2) 0 c ^ 2) ≤ 1 / 16 := by
  have h := expected_truncationError_sq_le average coefficient weight (1 / 2) 0 1
    (fun _ => false) average_positive coefficient_orthogonal coefficient_symmetric (by decide)
  have hDegree : Ico (0 + 1) (1 + 1) = {1} := by decide
  have hPaths : univ.filter (fun s => weight s = 1) = {true} := by decide
  rw [hDegree, sum_singleton, FourierWeight, hPaths, sum_singleton] at h
  norm_num [average_apply, coefficient] at h
  exact h

example : noisyOutput coefficient weight (1 / 2) false (fun _ => false) -
    truncatedOutput coefficient weight (1 / 2) 0 false (fun _ => false) = 1 / 8 := by
  rw [noisyOutput_sub_truncatedOutput]
  have hPaths : univ.filter (fun s => 0 < weight s) = {true} := by decide
  rw [hPaths, sum_singleton]
  norm_num [weight, coefficient]

example {budget : ℝ} (hAC : (2 : ℝ) ^ 1 * ∑ x : Fin 1 → Bool,
    average (fun c => noisyOutput coefficient weight 1 c x ^ 2) ≤ budget) :
    average (fun c => truncationError coefficient weight (1 - 1 / 2) 0 c ^ 2) ≤
      Real.exp (-1) * budget := by
  have h := expected_truncationError_sq_le_of_antiConcentration average coefficient weight
    (1 / 2) budget 0 1 (fun _ => false) (by constructor <;> norm_num)
    average_positive coefficient_orthogonal coefficient_symmetric (by decide) hAC
  norm_num at h ⊢
  exact h

end QatlibTests.NoisyCircuit22FourierTail
