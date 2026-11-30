/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.StateTesting26.MainResults.Channels.LudersChannel
import Qatlib.Papers.StateTesting26.MainResults.Moments.OutcomeMaps
import Mathlib.Tactic.NormNum

open Qatlib.Papers.StateTesting26.MainResults.Moments
open Qatlib.Papers.StateTesting26.MainResults.Model
open Qatlib.Papers.StateTesting26.MainResults.Moments
open Qatlib.Papers.StateTesting26.MainResults.Channels (stdBasisProj)

noncomputable section

/-- A trace-one state on two levels gives weight two at the identity. -/
example : uniformDensity (maximallyMixed 2 (by decide)) 1 = 2 :=
  uniformDensity_one _

/-- The two-qubit all-zero state and matching outcome give point weight three. -/
example :
    let P := stdBasisProj (fun _ : Fin 2 => (0 : Fin 2))
    hayashiDensity (d := 2) (m := 1) P P = 3 := by
  let P := stdBasisProj (fun _ : Fin 2 => (0 : Fin 2))
  change hayashiDensity (d := 2) (m := 1) P P = 3
  have hP : P * P = P := by
    simp only [P, stdBasisProj, Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    split_ifs <;> simp
  have hTrace : P.trace = 1 := by simp [P, stdBasisProj, Matrix.trace_diagonal]
  have hDim : dimSym 2 (1 + 1) = 3 := by decide
  rw [hayashiDensity, hP, hTrace, hDim]
  norm_num

/-- Restricting to constant words retains the one-register identity shift at copy count two. -/
example : agpMap (d := 2) (n := 2) 0 =
    (agpEstimator (d := 2) (n := 2) 0).submatrix (fun i _ => i) (fun i _ => i) := by
  let e : Fin 2 ↪ (Fin 2 → Fin 2) :=
    ⟨fun i _ => i, fun _ _ h => congrFun h 0⟩
  exact agpMap_submatrix_agpEstimator e 0

/-- The explicit first moment is inverted on a concrete two-copy matrix. -/
example : agpMap (n := 2) (hayashiFirstMoment (d := 2) (m := 1) 1) =
    reduceFirst (d := 2) (m := 1) 1 :=
  agpMap_hayashiFirstMoment (d := 2) (m := 1) 1

/-- Both public second-moment expressions agree for a concrete pair of marginals. -/
example : conditionalSecondMoment (reduceFirst (d := 2) (m := 1) 1)
    (reduceFirstTwo (d := 2) (m := 0) 1) 1 2 = agpSecondMoment (d := 2) (m := 0) 1 :=
  conditionalSecondMoment_one_eq_agpSecondMoment (d := 2) (m := 0) 1
