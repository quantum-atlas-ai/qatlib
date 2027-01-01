/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.GridBound.Margin
public import Qatlib.Papers.QAOABddOcc14.MainResults.Physical.State
public import Qatlib.Papers.QAOABddOcc14.MainResults.GoodSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Worst-case guarantees (43)–(45) for the actual measured objective
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.GridBound

open Real (log exp sqrt)

open Real (pi)
open Physical
open Filter hiding pi

variable {n D : ℕ} {A : E3Instance n}

/-- Target number of satisfied equations in (45). -/
def target (D m : ℕ) : ℝ := (1/2 + 1/(101 * sqrt D * log D)) * m

/-- The cost counts satisfied clauses, including the baseline in (5). -/
theorem target_eq (D m : ℕ) : target D m = (m:ℝ)/2 + gain D m := by
  unfold target gain
  ring

/-- Equation (44) with a certified surplus for the sampled output. -/
theorem equation44 (hb : A.BoundedOccurrence D) (hd : 0 < D) (h : 10^9 ≤ log D) :
    ∃ i ≤ order D, target D A.numEquations + slack D A.numEquations ≤
      (clauses A).mean (p := 1) (fun _ => pi/4) (fun _ => angle D (order D) i) := by
  obtain ⟨i,hi,he⟩ := grid hb hd (order_odd D)
  refine ⟨i,hi,?_⟩
  rw [mean,target_eq,add_assoc]
  exact add_le_add_right ((margin hd h A.numEquations).trans he) _

/-- The string guarantee in (45), for every instance, with no hypothesis
on the numerical remainder or the supply of optimizing angles. -/
theorem equation45 (hb : A.BoundedOccurrence D) (hd : 0 < D) (h : 10^9 ≤ log D) :
    ∃ z : Basis n, target D A.numEquations ≤ A.satisfiedCount z := by
  obtain ⟨i,_,he⟩ := equation44 hb hd h
  rw [mean,target_eq] at he
  rw [target_eq]
  refine exists_string_of_expectation_normalized A (angle D (order D) i) (pi/4) _ ?_
  have hx : 0 < log D := by linarith
  have hs : 0 ≤ slack D A.numEquations := by unfold slack; positivity
  linarith only [he,hs]

/-- All cutoff assumptions hold uniformly beyond some finite degree. -/
theorem large_degree : ∀ᶠ D : ℕ in atTop, 0 < D ∧ 10^9 ≤ log D :=
  (eventually_gt_atTop 0).and ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    (eventually_ge_atTop (10^9)))

/-- Worst-case asymptotic theorem, with the threshold independent of
the equation count, the number of bits and the prescribed parities. -/
theorem worst : ∀ᶠ D : ℕ in atTop, ∀ {n : ℕ} (A : E3Instance n), A.BoundedOccurrence D →
    ∃ z : Basis n, target D A.numEquations ≤ A.satisfiedCount z := by
  filter_upwards [large_degree] with D hD n A hb
  exact equation45 hb hD.1 hD.2

end Qatlib.Papers.QAOABddOcc14.MainResults.GridBound
