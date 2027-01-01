/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.Nested
public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.AverageVariance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cancellation of the smaller derivative projection in (6.14)

The fully sampled input shown here has probability one quarter.
It violates the pointwise projection bound precisely when nested
scopes are admitted. The bound in expectation remains valid.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Nested

open PredicateFour.CSPFamily PredicateFour.Typicality PredicateFour.CSPModel
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-- Only the common site none is greedy. -/
def marked (v : Site) := decide (v = none)

/-- Both original tables, without complementing either one. -/
def direct (_ : Fin 2) := true

/-- The specified input has positive mass in the independent ensemble. -/
theorem mass : family.instanceLaw.prob direct = 1/4 := by
  change (∏ _ : Fin 2, (1:ℝ)/2) = 1/4
  norm_num

/-- Both labels are active in the designated group. -/
theorem all_active : Greedy.active family.scope marked none = Finset.univ := by
  ext i
  simp only [Greedy.active,Dependence.atVertex,Finset.mem_filter,Finset.mem_univ,true_and,
    iff_true]
  constructor
  · fin_cases i <;> simp [family,base,binary,ternary]
  · exact fun _ _ => rfl

/-- The two nonconstant one-variable terms cancel while the mixed
character of the larger scope survives. -/
theorem derivative_sum (x : Site → Bool) :
    Greedy.response family marked x none direct =
      1/4 + 1/4 * charFun {some false,some true} x := by
  rw [Greedy.response,all_active,Greedy.subtotal]
  change (∑ i : Fin 2, Greedy.gradient family none x i (direct i)) = _
  rw [Fin.sum_univ_two]
  change Greedy.slope (signed binary true) none x +
    Greedy.slope (signed ternary true) none x = _
  rw [(slopes true).1,(slopes true).2,sgn_true]
  ring

/-- The actual frozen deviation. -/
theorem deviation (x : Site → Bool) :
    Arity.frozen family marked none direct x = 1/4 * charFun {some false,some true} x := by
  have hz : uniformExpect (charFun ({some false,some true} : Finset Site)) = 0 := by
    rw [← Walsh.empty,Walsh.orthogonal,ite_eq_right (by simp)]
  rw [Arity.frozen,Centered.delta,Centered.threshold,derivative_sum,
    funext derivative_sum,uniformExpect_add,uniformExpect_const,uniformExpect_smul,hz]
  ring

/-- A true violation of the frozen, pointwise inequality on a
positive-mass input, together with its scope boundary. -/
theorem equation614_counterexample :
    family.Typical ∧ Function.Injective family.scope ∧
    (∀ i, 2 ≤ (family.scope i).card) ∧ family.BoundedArity 3 ∧
    (∀ i p, Walsh.coeff (family.pred i p).val (family.scope i) ≠ 0) ∧
    (family.scope 0 ∩ family.scope 1).card = 2 ∧ family.instanceLaw.prob direct = 1/4 ∧
    uniformCube.variance (Arity.frozen family marked none direct) = 1/16 ∧
    (∑ i ∈ Greedy.active family.scope marked none,
      Walsh.coeff (family.pred i (direct i)).val (family.scope i)^2) = 1/8 := by
  refine ⟨typical,?_,?_,?_,?_,by decide,mass,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i
    fin_cases i <;> decide
  · intro i
    fin_cases i <;> decide
  · intro i p
    rw [coefficient]
    cases p <;> norm_num
  · have he (x : Site → Bool) : Arity.frozen family marked none direct x ^ 2 = 1/16 := by
      rw [deviation,mul_pow,sq (charFun _ _),Walsh.mul_self]
      norm_num
    rw [Arity.frozen_variance,Bonami.moment,funext he,uniformExpect_const]
  · rw [all_active]
    change (∑ i : Fin 2, Walsh.coeff (family.pred i true).val (family.scope i)^2) = 1/8
    rw [Fin.sum_univ_two,coefficient,coefficient,sgn_true]
    norm_num

end Qatlib.Papers.QAOACSP16.MainResults.Nested
