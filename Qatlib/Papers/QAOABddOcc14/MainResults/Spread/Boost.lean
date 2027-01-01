/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Spread.EveryRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Boosting a constant measurement probability by independent trials
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Spread

variable {n : ℕ}
open scoped BigOperators
open Readout Physical GridBound

variable {D m k : ℕ} {A : E3Instance n}

open Qatlib.Papers.QAOAOrig14.MainResults
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open FinDist

variable {r : ℕ}

open Real (log exp)

/-- Converting a single-shot probability into a bound for an explicit
number of independent trials. -/
theorem power {p b : ℝ} (hp : 0 ≤ p) (hb : 0 < b) (h : p ≤ 1 - 1/b)
    (hm : 0 < m) (hr : b * log m ≤ r) :
    p ^ r ≤ 1/(m:ℝ) := by
  have hf : p ≤ exp (-(1/b)) := h.trans (by
    rw [sub_eq_neg_add]
    exact Real.add_one_le_exp _)
  refine (pow_le_pow_left₀ hp hf r).trans ?_
  have he : log m ≤ (r:ℝ) / b := (le_div_iff₀ hb).mpr ((mul_comm _ _).le.trans hr)
  rw [← Real.exp_nat_mul,mul_neg,← mul_div_assoc,mul_one,
    Real.exp_neg,one_div,inv_le_inv₀ (by positivity) (by positivity)]
  exact (Real.exp_log (show (0:ℝ) < m by exact_mod_cast hm)).ge.trans (Real.exp_le_exp.mpr he)

/-- A setting tested on its own, with the paper's trial count. -/
def single (A : E3Instance n) (D : ℕ) (i : Fin (order D + 1)) : ℝ :=
  (Sampling.law (clauses A) (point i).1 (point i).2).probEvent
    (fun ω : Fin (shots A.numEquations) → Basis n =>
      ∃ j, target D A.numEquations ≤ (clauses A).cost (ω j))

/-- Exact two-outcome split under the physical law. -/
theorem single_eq (A : E3Instance n) (D : ℕ) (i : Fin (order D + 1)) :
    single A D i +
      (missed A D (angle D (order D) i) (Real.pi/4)) ^ shots A.numEquations = 1 := by
  have h := Sampling.records_partition (clauses A) (point i).1 (point i).2
    (target D A.numEquations) (shots A.numEquations)
  rw [FiniteLikelihood.all_samples_mass _ _
    (fun x => (clauses A).cost x < target D A.numEquations)] at h
  unfold single missed
  simp only [Sampling.law,point,Physical.weight] at h ⊢
  exact h

/-- The total miss mass is nonnegative. -/
theorem nonneg (A : E3Instance n) (D : ℕ) (γ β : ℝ) : 0 ≤ missed A D γ β :=
  Finset.sum_nonneg fun x _ => measWeight_nonneg A γ β x

/-- With sufficiently many equations and small slack, the m log m trials
succeed at any single setting in the interval. -/
theorem low_single (hd : 0 < D) (hx : 10^9 ≤ log D) (hm : 16384 ≤ A.numEquations)
    (hs : slack D A.numEquations < 2) (i : Fin (order D + 1)) :
    1 - 1/(A.numEquations:ℝ) ≤ single A D i := by
  have hp : 0 < A.numEquations := by omega
  have hl := Real.log_nonneg (show (1:ℝ) ≤ A.numEquations by exact_mod_cast hp)
  have h := power (nonneg A D _ _) (by norm_num : (0:ℝ) < 16384)
    (mass hd hx hp hs (angle_bound D (order D) i) (Real.pi/4))
    hp (r := shots A.numEquations) (by
      refine le_trans ?_ (Nat.le_ceil _)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hl)
  linarith only [h,single_eq A D i]

end Qatlib.Papers.QAOABddOcc14.MainResults.Spread
