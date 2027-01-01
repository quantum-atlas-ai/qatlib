/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Optimal.Lower
public import Qatlib.Papers.QSearchBoyer98.MainResults.RestartAsymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integer attainability of the global sparse restart coefficient
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Optimal

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Concepts.SearchStopping.RestartLaw

open Filter Topology

variable {z : ℝ}

/-- An implementable integer length obtained by rounding down the
limiting prescription at positive angle θ. -/
def length (z θ : ℝ) : ℕ := ⌊z/(4*θ)⌋₊

/-- Rounding this length changes the scaled rotation by at most θ. -/
theorem bracket (hz : Root z) {θ : ℝ} (hθ : 0 < θ) :
    z/4 - θ ≤ θ*length z θ ∧ θ*length z θ ≤ z/4 := by
  have hp := (location hz).2.2.1
  have h := Nat.floor_le (by positivity : 0 ≤ z/(4*θ))
  have he := Nat.lt_floor_add_one (z/(4*θ))
  rw [le_div_iff₀ (by positivity)] at h
  rw [div_lt_iff₀ (by positivity)] at he
  unfold length
  constructor <;> linarith only [h,he]

/-- The optimal leading iteration count is an actual limit of integers
scaled by θ. -/
theorem length_limit (hz : Root z) :
    Tendsto (fun θ => θ*(length z θ:ℝ)) (𝓝[>] 0) (𝓝 (z/4)) := by
  have hc : Tendsto (fun θ : ℝ => θ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hl := (tendsto_const_nhds (x := z/4)).sub hc
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with θ hθ
    exact (bracket hz hθ).1
  · filter_upwards [self_mem_nhdsWithin] with θ hθ
    exact (bracket hz hθ).2

/-- The success probability from a family of integer lengths. -/
theorem prob_limit {j : ℝ → ℕ}
    (hj : Tendsto (fun θ => θ*(j θ:ℝ)) (𝓝[>] 0) (𝓝 (z/4))) :
    Tendsto (fun θ => prob θ (j θ)) (𝓝[>] 0) (𝓝 (Real.sin (z/2)^2)) := by
  have hc : Tendsto (fun θ : ℝ => θ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (hj.const_mul 2).add hc
  have hv := (Real.continuous_sin.continuousAt.tendsto.comp h).pow 2
  rw [show 2*(z/4)+0 = z/2 by ring] at hv
  refine hv.congr' (Eventually.of_forall fun θ => ?_)
  dsimp only [Function.comp_apply,Pi.pow_apply,prob]
  rw [show (2*(j θ:ℝ)+1)*θ = 2*(θ*j θ)+θ by ring]

/-- The rounded length has strictly positive success and is eventually
at least one. It is therefore a feasible comparison for any optimum. -/
theorem feasible (hz : Root z) (d : ℝ) :
    ∀ᶠ θ in 𝓝[>] (0:ℝ), Allowed θ d (length z θ) := by
  obtain ⟨_,_,hp,hs,_⟩ := location hz
  have hn := length_limit hz
  filter_upwards [self_mem_nhdsWithin,hn.eventually (lt_mem_nhds (by positivity : 0 < z/4)),
    (prob_limit hn).eventually (lt_mem_nhds (by positivity : 0 < Real.sin (z/2)^2))]
    with θ hθ hj hh
  refine ⟨Or.inl (Nat.pos_of_ne_zero ?_),hh⟩
  intro he
  simp [he] at hj

/-- Every fixed per-attempt charge has the same scaled limit at this
explicit length. -/
theorem cost_limit (hz : Root z) (d : ℝ) :
    Tendsto (fun θ => scaled θ d (length z θ)) (𝓝[>] 0) (𝓝 (coefficient z)) := by
  have hc : Tendsto (fun θ : ℝ => θ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hn := length_limit hz
  have hs := (location hz).2.2.2.1
  have hv := (hn.add (hc.mul_const d)).div (prob_limit hn) (by positivity)
  rw [zero_mul,add_zero,show z/4/Real.sin (z/2)^2 = coefficient z by
    unfold coefficient;ring] at hv
  refine hv.congr' (Eventually.of_forall fun θ => ?_)
  exact (congrArg (· / prob θ (length z θ)) (mul_add θ (length z θ:ℝ) d)).symm

end Qatlib.Papers.QSearchBoyer98.MainResults.Optimal
