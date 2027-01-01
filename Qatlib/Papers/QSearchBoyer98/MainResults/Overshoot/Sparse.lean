/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Optimal.Limits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Loss of success from doubling the search time or misjudging the density
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Overshoot

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Optimal


open Filter hiding pi
open Topology

/-- The nominal amplitude is x. The true one is r times as large.
This limit allows any integer rounding with the specified leading cost. -/
theorem law {a r : ℝ} (hr : 0 < r) {j : ℝ → ℕ}
    (hj : Tendsto (fun x => x*(j x:ℝ)) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun x => prob (Real.arcsin (r*x)) (j x)) (𝓝[>] 0)
      (𝓝 (Real.sin (2*a*r)^2)) := by
  have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hx : Tendsto (fun x => r*x) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using hi.const_mul r,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (hp : 0 < x)
    exact mul_pos hr hp
  have hc : Tendsto (fun x => Real.arcsin (r*x)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using! (Real.continuous_arcsin.tendsto 0).comp (tendsto_nhdsWithin_iff.mp hx).1
  have h := (((hj.mul_const r).mul (tendsto_arcsin_div_self.comp hx)).const_mul 2).add hc
  have he := (Real.continuous_sin.continuousAt.tendsto.comp h).pow 2
  rw [show 2*(a*r*1)+0 = 2*a*r by ring] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with x (hp : 0 < x)
  dsimp only [Function.comp_apply,Pi.pow_apply,prob]
  congr 2
  field_simp

/-- Literal integer round-down of the target time. -/
theorem floored {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => x*(⌊a/x⌋₊:ℝ)) (𝓝[>] 0) (𝓝 a) := by
  have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hl := (tendsto_const_nhds (x := a)).sub hi
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hp : 0 < x)
    have h := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (a/x))
    linarith
  · filter_upwards [self_mem_nhdsWithin] with x (hp : 0 < x)
    exact (mul_comm _ _).le.trans ((le_div_iff₀ hp).mp (Nat.floor_le (by positivity)))

/-- Twice the near-certain iteration count drives success to zero. -/
theorem twice :
    Tendsto (fun x : ℝ => prob (Real.arcsin x) ⌊(pi/2)/x⌋₊) (𝓝[>] 0) (𝓝 0) := by
  have h := law (by norm_num : (0:ℝ) < 1)
    (floored (by positivity : 0 < pi/2))
  simpa only [one_mul,mul_one,show 2*(pi/2) = pi by ring,Real.sin_pi,zero_pow
    (by decide : 2 ≠ 0)] using h

/-- A count of four times a fixed positive square has amplitude 2k
times the single-hit amplitude. The single-hit schedule then fails
with probability tending to one. -/
theorem four_squares (k : ℕ) (hk : 0 < k) :
    Tendsto (fun x : ℝ => prob (Real.arcsin (2*k*x)) ⌊(pi/4)/x⌋₊)
      (𝓝[>] 0) (𝓝 0) := by
  have h := law (by positivity : (0:ℝ) < 2*k)
    (floored (by positivity : 0 < pi/4))
  rw [show 2*(pi/4)*(2*(k:ℝ)) = k*pi by ring,Real.sin_nat_mul_pi] at h
  simpa using h

end Qatlib.Papers.QSearchBoyer98.MainResults.Overshoot
