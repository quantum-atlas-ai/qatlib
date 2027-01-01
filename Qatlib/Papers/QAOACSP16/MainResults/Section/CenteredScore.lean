/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Section.Centered
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact expected score of the printed selection rule

The mask, the initial assignment and all tie bits can be held
fixed during the expectation over tables. This also gives an
identity for the average with independent random tie bits.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Centered

open PredicateFour.CSPModel PredicateFour.CSPFamily PredicateFour.Typicality
open Greedy Dependence
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable (F : CSPFamily V P) (r x b : V → Bool)

/-- The exact contribution of one sampled table in (6.19). -/
def improvement (i : Fin F.m) (ω : Fin F.m → P) :=
  (F.pred i (ω i)).val (output F r x b ω) - constraintMean (F.pred i (ω i))

/-- The sum in (6.19) uses no further sample for the baseline. -/
theorem score_sum (ω : Fin F.m → P) :
    gain F r x b ω = ∑ i, improvement F r x b i ω := by
  change (∑ i, (F.pred i (ω i)).val (output F r x b ω)) -
    ((∑ i, constraintMean (F.pred i (ω i))) / F.m) * F.m = _
  rw [div_mul_cancel₀ _ (by exact_mod_cast F.hm.ne')]
  simp only [improvement,Finset.sum_sub_distrib]

/-- The expectation over both the input and the two uniform masks. -/
def average (b : V → Bool) :=
  F.instanceLaw.expect fun ω => uniformCube.expect fun r =>
    uniformCube.expect fun x => gain F r x b ω

/-- Independent tie bits may be sampled in an outer average. -/
theorem average_eq :
    average F b = uniformCube.expect fun r =>
      uniformCube.expect fun x => F.instanceLaw.expect (gain F r x b) := by
  rw [average,Avg.swap F.instanceLaw uniformCube]
  refine congrArg uniformCube.expect (funext fun r => ?_)
  exact Avg.swap F.instanceLaw uniformCube (fun ω x => gain F r x b ω)

/-- Translation to the family baseline and the mean satisfied fraction. -/
theorem fraction :
    F.instanceLaw.expect (fun ω => uniformCube.expect fun r =>
      uniformCube.expect fun x => satFraction (F.instance ω) (output F r x b ω)) =
      F.muFamily + 1/(F.m:ℝ) * average F b := by
  have he (ω r x) :
      satFraction (F.instance ω) (output F r x b ω) =
        mu (F.instance ω) + 1/(F.m:ℝ) * gain F r x b ω := by
    have hp : 0 < (F.m:ℝ) := Nat.cast_pos.mpr F.hm
    change satValue (F.instance ω) (output F r x b ω) / F.m = _
    rw [gain]
    field_simp
    ring
  simp_rw [he]
  simp only [Avg.add,Avg.constant,Avg.mul]
  rw [CSPFamily.muFamily_eq_expect]
  rfl

variable (ht : F.Typical)
include ht

/-- The inactive contribution vanishes after subtraction of the
realized table mean, as needed in place of (6.6). -/
theorem inactive (i : Fin F.m) (hi : ∀ j, i ∉ active F.scope r j) :
    F.instanceLaw.expect (improvement F r x b i) = 0 :=
  fresh (fun _ => F.law) (fun y p => (F.pred i p).val y - constraintMean (F.pred i p))
    (unaffected F r x b i hi) (Finset.notMem_erase _ _) (ht i)

private theorem assign (i : Fin F.m) :
    F.instanceLaw.expect (improvement F r x b i) =
      ∑ j, if i ∈ active F.scope r j then F.instanceLaw.expect (improvement F r x b i) else 0 := by
  by_cases h : ∃ j, i ∈ active F.scope r j
  · obtain ⟨j,hj⟩ := h
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _),ite_eq_left hj]
    intro t _ htj
    exact ite_eq_right (fun hi => htj (only_site F.scope hi hj))
  push Not at h
  rw [inactive F r x b ht i h]
  simp

/-- Equation (6.10) at fixed partition and fixed initial assignment. -/
theorem equation610 (j : V) :
    (∑ i ∈ active F.scope r j, F.instanceLaw.expect (improvement F r x b i)) =
      F.instanceLaw.expect (term F r x b j) := by
  have he (ω : Fin F.m → P) (i : Fin F.m) (hi : i ∈ active F.scope r j) :
      improvement F r x b i ω = offset (F.pred i (ω i)) j x +
        sgn (output F r x b ω j) * gradient F j x i (ω i) := by
    apply Greedy.split
    intro t ht htj
    rw [F.pred_scope] at ht
    rw [output,active_bit F.scope hi ht]
    simp [htj]
  have hh (ω : Fin F.m → P) :
      (∑ i ∈ active F.scope r j, improvement F r x b i ω) =
       (∑ i ∈ active F.scope r j, offset (F.pred i (ω i)) j x) + term F r x b j ω := by
    rw [Finset.sum_congr rfl (he ω),Finset.sum_add_distrib,← Finset.mul_sum]
    rfl
  rw [← Avg.collect,funext hh,Avg.add,
    Avg.collect F.instanceLaw (active F.scope r j) (fun i ω => offset (F.pred i (ω i)) j x)]
  have hz (i : Fin F.m) :
      F.instanceLaw.expect (fun ω => offset (F.pred i (ω i)) j x) = 0 := by
    rw [CSPFamily.instanceLaw,independentSampleLaw_expect_coord _ i
      (fun p => offset (F.pred i p) j x)]
    exact offset_centered j F.law (F.pred i) (ht i) x
  rw [Finset.sum_eq_zero fun i _ => hz i,zero_add]

/-- Full expectation identity with the bias term retained. -/
theorem decomposition :
    F.instanceLaw.expect (gain F r x b) = ∑ j, F.instanceLaw.expect (term F r x b j) := by
  rw [funext (score_sum F r x b),Avg.collect,
    Finset.sum_congr rfl (fun i _ => assign F r x b ht i),Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,equation610 F r x b ht]

end Qatlib.Papers.QAOACSP16.MainResults.Centered
