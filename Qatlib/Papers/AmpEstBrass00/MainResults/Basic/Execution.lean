/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Basic.Bill
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The executed branches of the zero test
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Basic

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open AmplitudeReadoutRefined
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix

variable {N M k : ℕ}

variable {ε : ℝ}

abbrev Trace (N : ℕ) := History N × Fin (checkGrid N)

def joint (hN : 0 < N) (S : Finset (Fin N)) : FinDist (Trace N) :=
  (doubling hN S).independentPair (counting hN S (valid N))

/-- Only a zero from the extra, actually executed test leads to a direct return. -/
def early (r : Trace N) : Prop :=
  basicApproxCountStop N r.1 = basicApproxCountLoopCap N ∧ r.2.val = 0

theorem mixture (hN : 0 < N) (S : Finset (Fin N)) (ω : History N)
    (a b : ℝ) :
    (counting hN S (valid N)).expect (fun z => if early (ω,z) then a else b) =
      (1-pass hN S ω) * a + pass hN S ω * b := by
  by_cases h : basicApproxCountStop N ω = basicApproxCountLoopCap N
  · let z : Fin (checkGrid N) := ⟨0,lt_of_lt_of_le (by decide) (valid N)⟩
    let p := counting hN S (valid N)
    have hu : (∑ i : Fin (checkGrid N), p.prob i * (if early (ω,i) then a-b else 0)) =
        miss hN S * (a-b) := by
      rw [sum_eq_single z]
      · rw [ite_eq_left (show early (ω,z) from ⟨h,rfl⟩)]
        rfl
      · intro i _ hi
        rw [ite_eq_right (show ¬early (ω,i) from fun hp => hi (Fin.ext hp.2)),mul_zero]
      · simp
    have hv : ∀ i, (if early (ω,i) then a else b) =
        (if early (ω,i) then a-b else 0) + b := by
      intro i
      split <;> ring
    simp_rw [hv]
    rw [combine,fixed_average,pass,ite_eq_left h]
    change (∑ i, p.prob i * (if early (ω,i) then a-b else 0)) + b = _
    rw [hu]
    ring
  · have he (i : Fin (checkGrid N)) : ¬early (ω,i) := fun ht => h ht.1
    simp only [ite_eq_right (he _),fixed_average,pass,ite_eq_right h,sub_self,
      zero_mul,zero_add,one_mul]

/-- Probability of success after fixing the loop and check labels. -/
def readChance (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1)
    (r : Trace N) : ℝ :=
  if early r then (if (S.card:ℝ) ≤ ε*S.card then 1 else 0)
  else basicApproxCountFinalGood hN S ε r.1 (final_valid e u r.1)

theorem read_average (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1) :
    (joint hN S).expect (readChance hN S e u) = successRate hN S e u := by
  rw [joint,average_pair,successRate]
  congr 1
  funext ω
  unfold readChance conditional
  rw [mixture hN S ω _ (basicApproxCountFinalGood hN S ε ω (final_valid e u ω))]
  split <;> simp

/-- The call list includes neither the check before the cap nor the
precision-dependent final grid on the early-return branch. -/
def execution (ε : ℝ) (r : Trace N) :=
  let m := basicApproxCountFinalM ε (basicApproxCountStop N r.1)
  if basicApproxCountStop N r.1 = basicApproxCountLoopCap N then
    recordGrids (fun l : Fin (basicApproxCountLoopCap N) => 2 * 2^l.val)
      (basicApproxCountExecFlag N r.1) (checkGrid N) ++ (if early r then [] else [m])
  else basicApproxCountExecutedGrids N ε r.1

theorem execution_price (ε : ℝ) (r : Trace N) :
    ((execution ε r).sum:ℝ) =
      (spent N r.1:ℝ) + (surcharge r.1:ℝ) +
      (if early r then 0 else (basicApproxCountFinalM ε (basicApproxCountStop N r.1):ℝ)) := by
  by_cases h : basicApproxCountStop N r.1 = basicApproxCountLoopCap N
  · simp only [execution,ite_eq_left h,List.sum_append,recordGrids_sum,surcharge,spent,
      basicApproxCountExecFlag,decide_eq_true_eq]
    split <;> simp
  · have he : ¬early r := fun ha => h ha.1
    simp only [execution,ite_eq_right h,ite_eq_right he,surcharge,
      basicApproxCount_executedGrids_eq,← basicApproxCount_sourceLedger_eq,basicApproxCountTotalCost,spent]
    simp

theorem price_average (hN : 0 < N) (S : Finset (Fin N)) (ε : ℝ) :
    (joint hN S).expect (fun r => ((execution ε r).sum:ℝ)) = checkedCost hN S ε := by
  rw [joint,average_pair,checkedCost]
  congr 1
  funext ω
  simp_rw [execution_price]
  rw [combine,fixed_average,mixture,mul_zero,zero_add]
  rfl

end Qatlib.Papers.AmpEstBrass00.MainResults.Basic
