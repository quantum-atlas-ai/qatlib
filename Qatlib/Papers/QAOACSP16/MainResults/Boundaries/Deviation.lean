/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Boundaries.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Input fluctuations of the measured lower bound

The signed coefficient squares use one independent input each. Their
centered sum and the deleted-phase residual enter one joint deviation
estimate so no independence between these two quantities is required.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Boundary

open Readout Estimate Greedy
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V P : Type} [Fintype P] [DecidableEq P] {m k D : ℕ}
  (A : Drive V P m)

/-- The expected squared mass is the same parameter as in the earlier
all-degree guarantee. -/
theorem energy_mean : A.samples.expect (energy A) = Generalized.mass A := by
  unfold energy Generalized.mass
  rw [Avg.collect A.samples Finset.univ
    (fun i x => A.amplitude i (x i)^2)]
  apply Finset.sum_congr rfl
  intro i _
  exact independentSampleLaw_expect_coord _ i (fun z => A.amplitude i z ^ 2)

/-- Each coordinate contributes at most one to the variance of the
realized mass. -/
theorem energy_variance (ha : A.bounded) :
    A.samples.expect (fun x => (energy A x - Generalized.mass A)^2) ≤ m := by
  let g (j : Fin m) (x : Fin m → P) :=
    ∑ i ∈ Finset.univ.erase j, A.amplitude i (x i)^2
  have hg (j) : ignores {j} (g j) := by
    intro x y
    apply Finset.sum_congr rfl
    intro i hi
    simp [Dependence.patch,(Finset.mem_erase.mp hi).1]
  have e : A.samples.expect (fun x => energy A x ^ 2) ≤
      (A.samples.expect (energy A))^2 + m := by
    apply (tensorization A.law (energy A) g hg).trans
    apply add_le_add le_rfl
    calc
      _ ≤ ∑ _ : Fin m, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        refine le_trans ?_ (Avg.constant A.samples 1).le
        apply Avg.mono
        intro x
        rw [energy,← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
        unfold g
        rw [add_sub_cancel_left]
        have h : |A.amplitude j (x j)| ≤ 1 := (ha _ _).trans (by norm_num)
        have hv : A.amplitude j (x j)^2 ≤ 1 := by
          simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2
        exact pow_le_one₀ (sq_nonneg _) hv
      _ = _ := by simp
  let c := Generalized.mass A
  have h (x) : (energy A x - c)^2 = energy A x ^ 2 - (2*c) * energy A x + c^2 := by ring
  change A.samples.expect (fun x => (energy A x - c)^2) ≤ _
  rw [funext h, Avg.add, Avg.sub, Avg.mul, Avg.constant, energy_mean]
  rw [energy_mean] at e
  unfold c
  linarith only [e]

/-- Constant in the mean-square estimate, depending only on the width. -/
def fluctuation (k : ℕ) := 2*((gain k)^2 + residualFactor k)

variable [Fintype V] [DecidableEq V]

/-- Joint signed fluctuation in the lower bound for the circuit mean. -/
def deviation (k : ℕ) (γ : ℝ) (x : Fin m → P) :=
  gain k * γ * (energy A x - Generalized.mass A) + residual A (angle k) γ x

/-- With γ on the degree scale, the full quadratic budget is proportional
to mγ² even for nonidentical bounded coefficient laws. -/
theorem deviation_second (ha : A.bounded) (hc : A.centered)
    (hi : Function.Injective A.support) (hd : A.degree D) {γ : ℝ} (hs : D*γ^2 ≤ 1)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hw : ∀ i, (A.support i).card ≤ k) :
    A.samples.expect (fun x => deviation A k γ x ^ 2) ≤
      fluctuation k * m * γ^2 := by
  have h (x) : deviation A k γ x ^ 2 ≤
      (2*(gain k * γ)^2) * (energy A x - Generalized.mass A)^2 +
        2 * residual A (angle k) γ x ^ 2 := by
    rw [deviation]
    nlinarith only [sq_nonneg (gain k * γ * (energy A x - Generalized.mass A) -
      residual A (angle k) γ x)]
  apply (Avg.mono A.samples h).trans
  rw [Avg.add, Avg.mul, Avg.mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left (energy_variance A ha) (by positivity))
    (mul_le_mul_of_nonneg_left (residual_bound A (angle k) γ ha hc hi hd hs hγ hg hw)
      (by norm_num : (0:ℝ) ≤ 2))).trans
  exact le_of_eq (by unfold fluctuation; ring)

end Qatlib.Papers.QAOACSP16.MainResults.Boundary
