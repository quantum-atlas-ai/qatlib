/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Limit
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Preassigned random baths and sites

Section 3 allows the choices to be random. Conditional on a preassigned
schedule the input bits are still uniform and the Metropolis rule is
unchanged. We integrate over an arbitrary probability law on schedules.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit

open Annealing Annealing.Bush Finset
open scoped Classical
variable {n : ℕ}

open MeasureTheory Filter
open scoped Topology

/-- Random schedules pay the mean conditional tracking error. No
independence between different sites or different baths is required. -/
theorem random_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (l : Ω → List (Trial n)) (δ : Ω → ℝ) (t : ℕ)
    (hi : Integrable (fun ω => initial (l ω)) μ) (hd : Integrable δ μ)
    (h : ∀ᵐ ω ∂μ, Cooling (l ω) ∧ (l ω).length ≤ t ∧ 0 ≤ δ ω ∧ Near (l ω) (δ ω)) :
    (∫ ω, initial (l ω) ∂μ) ≤ cost n t + ∫ ω, δ ω ∂μ := by
  have hc : Integrable (fun _ : Ω => cost n t) μ := integrable_const _
  refine (integral_mono_ae hi (hc.add hd) ?_).trans_eq ?_
  · filter_upwards [h] with ω hω
    exact full_bound _ hω.1 hω.2.2.1 hω.2.2.2 hω.2.1
  · simp only [Pi.add_apply]
    rw [integral_add hc hd]
    simp

/-- Under a polynomial proposal budget the overall success probability
tends to zero if the mean conditional mismatch tends to zero. The
probability space may vary with the problem size. -/
theorem random_limit {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)]
    (l : ∀ n, Ω n → List (Trial n)) (δ : ∀ n, Ω n → ℝ) (a k : ℕ)
    (hi : ∀ n, Integrable (fun ω => initial (l n ω)) (μ n))
    (hd : ∀ n, Integrable (δ n) (μ n))
    (h : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ n, Cooling (l n ω) ∧ (l n ω).length ≤ a*n^k ∧
      0 ≤ δ n ω ∧ Near (l n ω) (δ n ω))
    (he : Tendsto (fun n => ∫ ω, δ n ω ∂μ n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, initial (l n ω) ∂μ n) atTop (𝓝 0) := by
  have hu := (polynomial_cost a k).add he
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · exact Eventually.of_forall fun n => integral_nonneg (fun ω => initial_nonneg _)
  · filter_upwards [h] with n hn
    exact random_bound (μ n) (l n) (δ n) _ (hi n) (hd n) hn

end Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit
