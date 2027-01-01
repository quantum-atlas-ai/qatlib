/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.History
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Zero-error search with a random tape

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset MeasureTheory
namespace Deterministic
variable {n : ℕ}

/-- With arbitrary random coins, almost-sure validity on each label
and finite expected costs suffice for the same deterministic minimum. -/
theorem no_random_advantage {Ω : Type*} [MeasurableSpace Ω]
    (m : Measure Ω) [IsProbabilityMeasure m] {p : Ω → Policy (n+1)}
    {d : Ω → Fin (n+1) → ℕ} (h : ∀ x, ∀ᵐ ω ∂m, Stops (p ω) x [] x (d ω x))
    (hi : ∀ x, Integrable (fun ω => (d ω x:ℝ)) m) {μ : Fin (n+1) → ℝ}
    (hp : IsProbDist (n+1) μ) (ho : Antitone μ) :
    optimum μ ≤ average μ (fun x => ∫ ω, (d ω x:ℝ) ∂m) := by
  have he : ∀ᵐ ω ∂m, ∀ x, Stops (p ω) x [] x (d ω x) := ae_all_iff.mpr h
  have hl : ∀ᵐ ω ∂m, optimum μ ≤ ∑ x, μ x * (d ω x:ℝ) := by
    filter_upwards [he] with ω hω
    exact history_lower hω hp ho
  have hm (x) (_ : x ∈ (univ : Finset (Fin (n+1)))) :
      Integrable (fun ω => μ x * (d ω x:ℝ)) m := (hi x).const_mul _
  calc
    _ = ∫ _ : Ω, optimum μ ∂m := by simp
    _ ≤ ∫ ω, ∑ x, μ x * (d ω x:ℝ) ∂m := integral_mono_ae
      (integrable_const _) (integrable_finsetSum _ hm) hl
    _ = _ := by
      rw [integral_finsetSum _ hm]
      simp only [integral_const_mul,average]

/-- The two-label uniform input already separates the exact optimum
from the formula that also tests the last label. -/
theorem two :
    let μ : Fin 2 → ℝ := fun _ => 1/2
    IsProbDist 2 μ ∧ Antitone μ ∧ optimum μ = 1 ∧ classicalAverageQueries μ = 3/2 := by
  intro μ
  have hp : IsProbDist 2 μ := by norm_num [IsProbDist,μ]
  have ho : Antitone μ := fun _ _ _ => le_rfl
  have he : classicalAverageQueries μ = 3/2 := by
    norm_num [classicalAverageQueries,μ,Fin.sum_univ_two]
  refine ⟨hp,ho,?_,he⟩
  rw [optimum_eq hp ho,he]
  norm_num [μ]

end Deterministic

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
