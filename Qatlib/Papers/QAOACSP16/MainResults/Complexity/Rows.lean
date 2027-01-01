/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Complexity.Enumeration
public import Qatlib.Papers.QAOACSP16.MainResults.Uniform.Every

@[expose] public section

/-!
# Try every support row and compare the actual sampled scores

The good row is used exclusively in the proof. The selector
compares the integer hit counts of all candidate assignments.
There is no query for a distribution or a Fourier second moment.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Complexity.Rows

open PredicateFour.CSPModel PredicateFour.CSPFamily Selection Trial
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
open Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection (bestIndex le_bestIndex)

variable {X : Type} [Fintype X] [DecidableEq X] {l r : ℕ}

/-- Each row consists of r independent shots of that row's circuit. -/
def experiment (L : Fin l → FinDist X) (r : ℕ) : FinDist (Fin l → Fin r → X) :=
  independentSampleLaw fun i => independentSampleLaw fun _ => L i

/-- The probability of any event on one row agrees with its
original repeated-shot probability. -/
theorem marginal (L : Fin l → FinDist X) (t : Fin l) (E : (Fin r → X) → Prop)
    [DecidablePred E] :
    eventMass (experiment L r) (fun y => E (y t)) = (L t).probEvent E := by
  have h := independentSampleLaw_expect_coord (X := Fin r → X)
    (fun i => independentSampleLaw fun _ => L i) t (fun y => if E y then 1 else 0)
  simp only [FinDist.expect,mul_ite,mul_one,mul_zero,← Finset.sum_filter] at h
  exact h

variable {V P : Type} {m : ℕ}

/-- Compare the winners of the individual rows by their observed
numbers of satisfied constraints. -/
def choose (test : Fin m → P → (V → Bool) → Bool) (ω : Fin m → P)
    (hl : 0 < l) (hr : 0 < r) (y : Fin l → Fin r → V → Bool) :=
  let candidates t := answer test ω hr (y t)
  candidates (bestIndex hl fun i => count test ω (candidates i))

variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable {F : CSPFamily V P} {test : Fin F.m → P → (V → Bool) → Bool}

omit [DecidableEq V] in
/-- The comparison never lowers a row's satisfaction score. -/
theorem dominates_row (he : Trial.implements F test) (ω : Fin F.m → P)
    (hl : 0 < l) (hr : 0 < r) (y : Fin l → Fin r → V → Bool) (t : Fin l) :
    satFraction (F.instance ω) (answer test ω hr (y t)) ≤
      satFraction (F.instance ω) (choose test ω hl hr y) := by
  rw [satFraction,satFraction,← count_eq he,← count_eq he]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_bestIndex hl
    (fun i => count test ω (answer test ω hr (y i))) t)) (Nat.cast_nonneg _)

/-- A guarantee for a single good row transfers to the whole
experiment without paying a union bound over the number of rows. -/
theorem monotone (he : Trial.implements F test) (ω : Fin F.m → P)
    (L : Fin l → FinDist (V → Bool)) (hl : 0 < l) (hr : 0 < r) (a : ℝ) (t : Fin l) :
    (L t).probEvent (fun y => a ≤ satFraction (F.instance ω) (answer test ω hr y)) ≤
      eventMass (experiment L r) (fun y =>
        a ≤ satFraction (F.instance ω) (choose test ω hl hr y)) := by
  rw [← marginal]
  exact eventMass_mono _ _ _ fun y h => h.trans (dominates_row he ω hl hr y t)

end Qatlib.Papers.QAOACSP16.MainResults.Complexity.Rows
