/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.SpanProgram.WitnessReflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace QatlibTests.WitnessReflectionRegression

open Matrix
open Qatlib.Concepts.SpanProgram.WitnessReflection

private noncomputable def series : PortProgram (Fin 2) (Fin 2) (Fin 2) :=
  ⟨1, fun _ => 1, fun j => some (j, true)⟩

private noncomputable def parallel : PortProgram (Fin 1) (Fin 2) (Fin 2) :=
  ⟨Matrix.of fun _ _ => 1, fun _ => 1, fun j => some (j, true)⟩

/-- The enabled series edges provide one unit of each independent column. -/
private theorem series_positive :
    PositiveWitness series (fun _ => true) (fun _ => 1) := by
  refine ⟨by simp [series], ?_⟩
  simp [series, PortProgram.available]

example : positiveWitnessSize series (fun _ => true) = 2 := by
  rw [positive_witness_size_eq series_positive]
  · norm_num [positiveCost, Fin.sum_univ_two]
  · intro u hu
    have h : u = fun _ => 1 := by simpa [series] using hu.1
    rw [h]

private noncomputable def missingEdgeWitness : Fin 2 → ℝ := ![0, 1]

/-- The missing second series edge lets the dual vector annihilate the first available edge. -/
private theorem series_negative :
    NegativeWitness series (fun j => j == 0) missingEdgeWitness := by
  constructor
  · norm_num [series, dotProduct, Fin.sum_univ_two, missingEdgeWitness]
  · intro j hj
    have hj0 : j = 0 := by
      change ((j == 0) == true) = true at hj
      simpa using hj
    subst j
    simp [series, missingEdgeWitness]

example : negativeWitnessSize series (fun j => j == 0) = 1 := by
  rw [negative_witness_size_eq series_negative]
  · norm_num [negativeCost, positiveCost, series, Fin.sum_univ_two, missingEdgeWitness]
  · intro u hu
    have hu0 : u 0 = 0 := by simpa [series] using hu.2 0 rfl
    have hu1 : u 1 = 1 := by simpa [series, dotProduct, Fin.sum_univ_two, hu0] using hu.1
    norm_num [negativeCost, positiveCost, series, Fin.sum_univ_two, missingEdgeWitness, hu0, hu1]

example : positiveWitnessSize parallel (fun _ => true) = 1 / 2 := by
  let witness : Fin 2 → ℝ := fun _ => 1 / 2
  have hw : PositiveWitness parallel (fun _ => true) witness := by
    constructor
    · funext i
      norm_num [parallel, Matrix.mulVec, dotProduct, Fin.sum_univ_two, witness]
    · simp [parallel, PortProgram.available]
  rw [positive_witness_size_eq hw]
  · norm_num [positiveCost, Fin.sum_univ_two, witness]
  · intro u hu
    have huSum : u 0 + u 1 = 1 := by
      simpa [parallel, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hu.1 0
    simp [positiveCost, Fin.sum_univ_two, witness]
    nlinarith [sq_nonneg (u 0 - u 1), congrArg (fun z : ℝ => z ^ 2) huSum]

example : negativeWitnessSize parallel (fun _ => false) = 2 := by
  have hw : NegativeWitness parallel (fun _ => false) (fun _ => 1) := by
    constructor
    · norm_num [parallel, dotProduct, Fin.sum_univ_one]
    · simp [parallel, PortProgram.available]
  rw [negative_witness_size_eq hw]
  · norm_num [negativeCost, positiveCost, parallel, Matrix.vecMul, dotProduct,
      Fin.sum_univ_one, Fin.sum_univ_two]
  · intro u hu
    have hu0 : u 0 = 1 := by simpa [parallel, dotProduct, Fin.sum_univ_one] using hu.1
    norm_num [negativeCost, positiveCost, parallel, Matrix.vecMul, dotProduct,
      Fin.sum_univ_one, Fin.sum_univ_two, hu0]

example (h : Fin 2 → ℝ) : ¬ NegativeWitness series (fun _ => true) h :=
  witnesses_incompatible series_positive

example :
    (reflectionWalk series (fun _ => true)).mulVec (liftedWitness (fun _ => 1)) =
      liftedWitness (fun _ => 1) :=
  positive_witness_walk_fixed series_positive

example (z : Option (Fin 2) → ℂ)
    (hk : (kernelProjector (augmentedMap series)).mulVec z = z)
    (ha : (availableProjector series (fun j => j == 0)).mulVec z = z) : z none = 0 :=
  negative_witness_kernel_target_zero series_negative z hk ha

end QatlibTests.WitnessReflectionRegression
