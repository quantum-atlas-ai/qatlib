/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.Instruments.InstrumentCore.Measurement.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Failure in a two-stage discrimination measurement

Appendix A conditions the second measurement on failure of the first. The joint failure
therefore weights both conditional failure rates by the corresponding prior. A finite
projective experiment on two nonorthogonal preparations separates the correct law from
both printed expressions.
-/

namespace Qatlib.Papers.NonRwaDisc23.MainResults

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

variable {I : Type*} [Fintype I]

/-- The unconditional failure mass of the first test. -/
noncomputable def firstFailure (prior first : I → ℝ) : ℝ :=
  ∑ i, prior i * first i

/-- Equation (A8)'s unconditional success probability for the first test. -/
noncomputable def firstSuccess (prior first : I → ℝ) : ℝ :=
  ∑ i, prior i * (1 - first i)

/-- Equation (A8)'s second-stage success probability after failure of the first test. -/
noncomputable def secondSuccess (prior first second : I → ℝ) : ℝ :=
  ∑ i, (prior i * first i / firstFailure prior first) * (1 - second i)

/-- Failure of both tests, averaged over the initial label. -/
noncomputable def pairFailure (prior first second : I → ℝ) : ℝ :=
  ∑ i, prior i * first i * second i

/-- Complementing both stages gives total failure under nonzero conditioning mass. -/
theorem pair_failure_of_conditional_success (prior first second : I → ℝ)
    (hnorm : ∑ i, prior i = 1) (hmass : firstFailure prior first ≠ 0) :
    pairFailure prior first second =
      1 - (firstSuccess prior first + (1 - firstSuccess prior first) *
        secondSuccess prior first second) := by
  have hfirst : firstSuccess prior first = 1 - firstFailure prior first := by
    simp [firstSuccess, firstFailure, mul_sub, Finset.sum_sub_distrib, hnorm]
  have hsecond : firstFailure prior first * secondSuccess prior first second =
      firstFailure prior first - pairFailure prior first second := by
    calc
      _ = ∑ i, firstFailure prior first *
          ((prior i * first i / firstFailure prior first) * (1 - second i)) := by
        rw [secondSuccess, Finset.mul_sum]
      _ = ∑ i, (prior i * first i) * (1 - second i) := by
        apply Finset.sum_congr rfl
        intro i _
        field_simp [hmass]
      _ = _ := by simp [firstFailure, pairFailure, mul_sub, Finset.sum_sub_distrib]
  rw [hfirst, sub_sub_cancel, hsecond]
  ring

/-- The shared amplitude in the inconclusive outcome. -/
noncomputable def failureAmplitude : ℂ := (Real.sqrt (3 / 4) : ℝ)

/-- Two preparations with a common failure coordinate and disjoint correct coordinates. -/
noncomputable def sourceInputs (i : Fin 2) : QState (Fin 3) :=
  if i = 0 then ![failureAmplitude, 1 / 2, 0] else ![failureAmplitude, 0, 1 / 2]

private theorem failure_amplitude_norm : ‖failureAmplitude‖ ^ 2 = 3 / 4 := by
  rw [failureAmplitude, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4)]

private theorem failure_amplitude_square : failureAmplitude * failureAmplitude = 3 / 4 := by
  rw [failureAmplitude, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  norm_num

/-- Both physical input vectors have total Born mass one. -/
theorem source_inputs_normalized (i : Fin 2) : Normalized (sourceInputs i) := by
  unfold Normalized
  fin_cases i <;> norm_num [Fin.sum_univ_succ, sourceInputs, failure_amplitude_norm]

/-- The inner product of the two input states is exactly the common Born mass. -/
theorem source_inputs_overlap :
    (∑ j : Fin 3, star (sourceInputs 0 j) * sourceInputs 1 j) = (3 / 4 : ℂ) := by
  calc
    _ = failureAmplitude * failureAmplitude := by
      norm_num [Fin.sum_univ_succ, sourceInputs, failureAmplitude]
    _ = _ := failure_amplitude_square

/-- The other input's conclusive outcome has probability zero for both inputs. -/
theorem no_wrong_label (i : Fin 2) :
    BornProb (sourceInputs i) (if i = 0 then 2 else 1) = 0 := by
  fin_cases i <;> norm_num [BornProb, sourceInputs]

/-- The projective inconclusive outcome has probability three quarters. -/
theorem source_failure_born (i : Fin 2) : MeasureProb (sourceInputs i) ({0} : Finset (Fin 3)) = 3 / 4 := by
  fin_cases i <;> norm_num [MeasureProb, BornProb, sourceInputs, failure_amplitude_norm]

/-- The conditional states on the first failure are identical. -/
theorem common_post_measurement :
    PostMeasure (sourceInputs 0) ({0} : Finset (Fin 3)) = PostMeasure (sourceInputs 1) {0} := by
  funext j
  simp only [PostMeasure, source_failure_born, collapse_apply]
  by_cases h : j = 0
  · subst j
    simp [sourceInputs]
  · simp [h]

/-- The first-stage inconclusive probabilities in the concrete experiment. -/
noncomputable def concreteFirst (i : Fin 2) : ℝ :=
  MeasureProb (sourceInputs i) {0}

/-- The second measurement reports its entire outcome set as inconclusive. -/
noncomputable def concreteSecond (i : Fin 2) : ℝ :=
  MeasureProb (PostMeasure (sourceInputs i) {0}) Finset.univ

private theorem concrete_second_eq_one (i : Fin 2) : concreteSecond i = 1 := by
  apply measureProb_univ
  apply normalized_postMeasure
  rw [source_failure_born]
  norm_num

/-- The actual two-stage experiment separates both printed values from the joint failure. -/
theorem printed_pair_failure_counterexample :
    let prior : Fin 2 → ℝ := fun _ => 1 / 2
    pairFailure prior concreteFirst concreteSecond = 3 / 4 ∧
      prior 0 * concreteFirst 0 * concreteSecond 0 + concreteFirst 1 * concreteSecond 1 = 9 / 8 ∧
      1 - prior 0 * (firstSuccess prior concreteFirst + (1 - firstSuccess prior concreteFirst) *
        secondSuccess prior concreteFirst concreteSecond) = 7 / 8 := by
  have hfirst : concreteFirst = fun _ => 3 / 4 := funext source_failure_born
  have hsecond : concreteSecond = fun _ => 1 := funext concrete_second_eq_one
  dsimp only
  rw [hfirst, hsecond]
  norm_num [pairFailure, firstFailure, firstSuccess, secondSuccess, Fin.sum_univ_two]

end Qatlib.Papers.NonRwaDisc23.MainResults
