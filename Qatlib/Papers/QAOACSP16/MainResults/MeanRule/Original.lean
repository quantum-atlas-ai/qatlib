/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.MeanRule.SiteRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The original mean-centered assignment at every positive degree

For fixed maximum arity the mean satisfied fraction improves by a
positive multiple of 1/√D. The proof assumes all scopes have arity
at least two, distinct scopes as sets, and nonzero full coefficients.
Both fixed and independently randomized tie vectors are included.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.MeanRule

open PredicateFour.CSPModel PredicateFour.CSPFamily PredicateFour.Typicality
open Greedy Dependence
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable (F : CSPFamily V P) (b : V → Bool) {k D : ℕ}
variable (ht : F.Typical)
include ht

/-- Exact conversion from the sum of site gains to the printed total
excess in count units. -/
theorem total :
    Centered.average F b = ∑ j, gain F j b := by
  rw [Centered.average_eq]
  simp_rw [Centered.decomposition F _ _ b ht]
  simp only [gain,response,Avg.collect]

omit ht in
/-- The register expectation for the actual output with fixed tie vector b. -/
def observed :=
  F.instanceLaw.expect fun ω => uniformCube.expect fun r =>
    uniformCube.expect fun x => satFraction (F.instance ω) (Centered.output F r x b ω)

omit ht in
/-- Translate an average excess in count units to a satisfied fraction. -/
theorem transfer {c : ℝ}
    (h : c * F.m / Real.sqrt D ≤ Centered.average F b) :
    F.muFamily + c/Real.sqrt D ≤ observed F b := by
  rw [observed,Centered.fraction]
  have hp : 0 < (F.m:ℝ) := Nat.cast_pos.mpr F.hm
  refine add_le_add le_rfl (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ 1/(F.m:ℝ))))
  rw [← mul_div_assoc,mul_left_comm,one_div,inv_mul_cancel₀ hp.ne',mul_one]

variable (hb : ∀ i p x, (F.pred i p).val x = 0 ∨ (F.pred i p).val x = 1)
variable (hw : F.BoundedArity k) (h₂ : ∀ i, 2 ≤ (F.scope i).card)
variable (htop : ∀ i p, Walsh.coeff (F.pred i p).val (F.scope i) ≠ 0)
variable (hi : Function.Injective F.scope)
include hb hw h₂ htop hi

/-- First inequality of (6.19) with a fixed-k constant. -/
theorem degree_sum :
    fixed k * (∑ j, Real.sqrt (atVertex F.scope j).card) ≤ Centered.average F b := by
  rw [total F b ht,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => site_bound F j b ht hb hw h₂ htop hi

variable (hd : F.BoundedDegree D) (hD : 0 < D)
include hd hD

/-- At all positive degree bounds the printed assignment beats the
random baseline on average, for each fixed k. -/
theorem original : F.muFamily + fixed k / Real.sqrt D ≤ observed F b := by
  apply transfer
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (root_count F.scope
    (fun i => Finset.card_pos.mp (by have := h₂ i;omega)) hd hD)
      (fixed_pos k).le).trans (degree_sum F b ht hb hw h₂ htop hi)

/-- The same lower bound holds for any independent tie-vector law.
The bits of that vector may be dependent on each other. -/
theorem independent_ties (L : FinDist (V → Bool)) :
    F.muFamily + fixed k / Real.sqrt D ≤ L.expect (observed F) :=
  (Avg.constant L _).ge.trans
    (Avg.mono L fun b => original F b ht hb hw h₂ htop hi hd hD)

end Qatlib.Papers.QAOACSP16.MainResults.MeanRule
