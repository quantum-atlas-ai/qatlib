/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Untracked
public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Random
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The high-probability obstruction under arbitrary random schedules

Here there is no assumption on the discrepancy from equilibrium, even at
a single temperature. The choices are made independently of the initial
string and of the random acceptance decisions, as in a prescribed schedule.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit

open Annealing Annealing.Bush Finset
open scoped Classical
variable {n : ℕ}

open MeasureTheory Filter

/-- Arbitrary randomization of the preassigned lists cannot increase
the asymptotic success probability beyond one half. -/
theorem random_cap {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)]
    (l : ∀ n, Ω n → List (Trial n)) (A k : ℕ)
    (hi : ∀ n, Integrable (fun ω => initial (l n ω)) (μ n))
    (h : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ n, Cooling (l n ω) ∧ (l n ω).length ≤ A*n^k)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∫ ω, initial (l n ω) ∂μ n) < 1/2 + ε := by
  filter_upwards [h,half_upper A k (half_pos hε)] with n hn hu
  have hc : Integrable (fun _ : Ω n => 1/2+ε/2) (μ n) := integrable_const _
  refine lt_of_le_of_lt (integral_mono_ae (hi n) hc ?_) ?_
  · filter_upwards [hn] with ω hω
    exact (hu _ hω.1 hω.2).le
  · rw [integral_const,probReal_univ,one_smul]
    linarith

/-- In particular a preassigned random polynomial schedule cannot
have visits with probability tending to one, even under quenching. -/
theorem no_high_probability {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)]
    (l : ∀ n, Ω n → List (Trial n)) (A k : ℕ)
    (hi : ∀ n, Integrable (fun ω => initial (l n ω)) (μ n))
    (h : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ n, Cooling (l n ω) ∧ (l n ω).length ≤ A*n^k) :
    ¬Tendsto (fun n => ∫ ω, initial (l n ω) ∂μ n) atTop (nhds 1) := by
  intro ht
  have he := random_cap μ l A k hi h (by norm_num : (0:ℝ)<1/4)
  have hu := ht.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ)+1/4 < 1))
  obtain ⟨n,hl,hr⟩ := (he.and hu).exists
  exact (not_lt_of_ge hl.le) hr

end Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit
