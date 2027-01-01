/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Optimal.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# All optimal integer restart laws have the printed sparse asymptotics
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Optimal

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Concepts.SearchStopping.RestartLaw

open Filter hiding pi
open Topology

variable {d z : ℝ} {m : ℝ → ℕ}

/-- All minimizing choices have the same limiting angle. -/
theorem angle_limit (hz : Root z) (hd : 0 ≤ d)
    (hm : ∀ᶠ θ in 𝓝[>] (0:ℝ), Best θ d (m θ)) :
    Tendsto (fun θ => rotation θ (m θ)) (𝓝[>] 0) (𝓝 (z/2)) := by
  have ht : Tendsto (fun θ : ℝ => θ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := optimal_limit hz hd hm
  refine concentrate hz ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,hm,ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/10)),
      h.eventually (gt_mem_nhds (coarse hz).2)] with θ hθ he hu hv
    exact compact hθ hu hd he.1 hv
  · have hb := (((h.sub_const (coefficient z)).abs).const_mul 2).add ht
    rw [sub_self,abs_zero,mul_zero,add_zero] at hb
    refine squeeze_zero' ?_ ?_ hb
    · filter_upwards [self_mem_nhdsWithin,hm] with θ hθ he
      exact (small_gap hz hθ hd he.1).1
    · filter_upwards [self_mem_nhdsWithin,hm] with θ hθ he
      exact (small_gap hz hθ hd he.1).2

/-- Every optimizer, including an arbitrary rule for ties between two
integer lengths, obeys the asymptotic length prescription. -/
theorem optimum_length (hz : Root z) (hd : 0 ≤ d)
    (hm : ∀ᶠ θ in 𝓝[>] (0:ℝ), Best θ d (m θ)) :
    Tendsto (fun θ => θ*(m θ:ℝ)) (𝓝[>] 0) (𝓝 (z/4)) := by
  have ht : Tendsto (fun θ : ℝ => θ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := ((angle_limit hz hd hm).sub ht).div_const 2
  rw [show (z/2-0)/2 = z/4 by ring] at h
  refine h.congr' (Eventually.of_forall fun θ => ?_)
  rw [rotation]
  ring

/-- The resulting one-trial success probability has a unique limit too. -/
theorem optimum_probability (hz : Root z) (hd : 0 ≤ d)
    (hm : ∀ᶠ θ in 𝓝[>] (0:ℝ), Best θ d (m θ)) :
    Tendsto (fun θ => prob θ (m θ)) (𝓝[>] 0) (𝓝 (Real.sin (z/2)^2)) :=
  prob_limit (optimum_length hz hd hm)

/-- Convert the density variable ρ = t/N to the Grover angle. -/
def angle (ρ : ℝ) := Real.arcsin (sqrt ρ)

/-- All three limits in the original density, retaining the additive
charge for verification and the integer iteration choice. -/
theorem sparse (hz : Root z) (hd : 0 ≤ d)
    (hm : ∀ᶠ θ in 𝓝[>] (0:ℝ), Best θ d (m θ)) :
    Tendsto (fun ρ => sqrt ρ * (m (angle ρ):ℝ)) (𝓝[>] 0) (𝓝 (z/4)) ∧
    Tendsto (fun ρ => prob (angle ρ) (m (angle ρ))) (𝓝[>] 0) (𝓝 (Real.sin (z/2)^2)) ∧
    Tendsto (fun ρ => sqrt ρ * ((m (angle ρ):ℝ)+d) / prob (angle ρ) (m (angle ρ)))
      (𝓝[>] 0) (𝓝 (coefficient z)) := by
  have hi : Tendsto angle (𝓝[>] 0) (𝓝[>] 0) := tendsto_arcsin_sqrt
  have ha : Tendsto (fun ρ => sqrt ρ / angle ρ) (𝓝[>] 0) (𝓝 1) :=
    tendsto_sqrt_div_arcsin_sqrt
  have hp : ∀ᶠ ρ in 𝓝[>] (0:ℝ), 0 < angle ρ := hi.eventually self_mem_nhdsWithin
  refine ⟨?_,(optimum_probability hz hd hm).comp hi,?_⟩
  · have h := ha.mul ((optimum_length hz hd hm).comp hi)
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [hp] with ρ hr
    change sqrt ρ / angle ρ * (angle ρ * (m (angle ρ):ℝ)) = _
    rw [← mul_assoc,div_mul_cancel₀ _ hr.ne']
  · have h := ha.mul ((optimal_limit hz hd hm).comp hi)
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [hp] with ρ hr
    change sqrt ρ / angle ρ * scaled (angle ρ) d (m (angle ρ)) = _
    rw [scaled,← mul_div_assoc,← mul_assoc, div_mul_cancel₀ _ hr.ne']

end Qatlib.Papers.QSearchBoyer98.MainResults.Optimal
