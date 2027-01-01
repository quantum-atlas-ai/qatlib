/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Optimal.Length
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Existence and asymptotics of globally optimal integer restart lengths
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Optimal

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Concepts.SearchStopping.RestartLaw

open Filter Topology

variable {θ z d : ℝ} {j : ℕ}

/-- Compare with every feasible positive-success integer, at the same
density and per-trial charge. -/
def Best (θ d : ℝ) (j : ℕ) : Prop :=
  Allowed θ d j ∧ ∀ i : ℕ, Allowed θ d i → scaled θ d j ≤ scaled θ d i

/-- A single feasible comparison gives a finite cutoff for finding a
global minimizer among all nonnegative integer lengths. -/
theorem minimum (hθ : 0 < θ) (hd : 0 ≤ d) (hj : Allowed θ d j) :
    ∃ m : ℕ, Best θ d m ∧ m ≤ ⌈scaled θ d j / θ⌉₊ := by
  let n := ⌈scaled θ d j / θ⌉₊
  have cutoff (i : ℕ) (hi : Allowed θ d i) (he : scaled θ d i ≤ scaled θ d j) :
      i ≤ n := by
    have hp : θ*(i:ℝ) ≤ scaled θ d i := by
      rw [scaled,le_div_iff₀ hi.2]
      have hu : prob θ i ≤ 1 := Real.sin_sq_le_one _
      exact (mul_le_of_le_one_right (by positivity) hu).trans
        (by linarith only [mul_nonneg hθ.le hd])
    have ht : (i:ℝ) ≤ scaled θ d j / θ := by
      rw [le_div_iff₀ hθ,mul_comm]
      exact hp.trans he
    exact Nat.cast_le.mp (ht.trans (Nat.le_ceil _))
  let F := (Finset.range (n+1)).filter (Allowed θ d)
  have hf : j ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (cutoff j hj le_rfl)),hj⟩
  obtain ⟨m,hm,h⟩ := Finset.exists_min_image F (scaled θ d) ⟨j,hf⟩
  have ha := (Finset.mem_filter.mp hm).2
  refine ⟨m,⟨ha,?_⟩,cutoff m ha (h j hf)⟩
  intro i hi
  rcases le_total (scaled θ d j) (scaled θ d i) with he|he
  · exact (h j hf).trans he
  exact h i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (Nat.lt_succ_of_le (cutoff i hi he)),hi⟩)

/-- Every integer optimum, including ties, reaches the same asymptotic
coefficient. No stationary branch is assumed for the minimizers. -/
theorem optimal_limit (hz : Root z) (hd : 0 ≤ d) {m : ℝ → ℕ}
    (hm : ∀ᶠ θ in 𝓝[>] (0:ℝ), Best θ d (m θ)) :
    Tendsto (fun θ => scaled θ d (m θ)) (𝓝[>] 0) (𝓝 (coefficient z)) := by
  have hc : Tendsto (fun θ : ℝ => θ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hl := (tendsto_const_nhds (x := coefficient z)).div
    ((hc.const_mul 5).const_add 1) (by norm_num)
  rw [mul_zero,add_zero,div_one] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl (cost_limit hz d) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,hm] with θ hθ hj
    exact lower hz hθ hd hj.1
  · filter_upwards [hm,feasible hz d] with θ hj hi
    exact hj.2 _ hi

/-- Such integer optimizers exist simultaneously for every sufficiently
sparse angle. -/
theorem family (hz : Root z) (hd : 0 ≤ d) :
    ∃ m : ℝ → ℕ, (∀ᶠ θ in 𝓝[>] (0:ℝ), Best θ d (m θ)) ∧
      Tendsto (fun θ => scaled θ d (m θ)) (𝓝[>] 0) (𝓝 (coefficient z)) := by
  have h : ∀ᶠ θ in 𝓝[>] (0:ℝ), ∃ j : ℕ, Best θ d j := by
    filter_upwards [self_mem_nhdsWithin,feasible hz d] with θ hθ hj
    obtain ⟨i,hi,_⟩ := minimum hθ hd hj
    exact ⟨i,hi⟩
  let m (θ : ℝ) := if h : ∃ j, Best θ d j then h.choose else 0
  have he : ∀ᶠ θ in 𝓝[>] (0:ℝ), Best θ d (m θ) := by
    filter_upwards [h] with θ hh
    rw [show m θ = hh.choose by unfold m;simp [hh]]
    exact hh.choose_spec
  exact ⟨m,he,optimal_limit hz hd he⟩

end Qatlib.Papers.QSearchBoyer98.MainResults.Optimal
