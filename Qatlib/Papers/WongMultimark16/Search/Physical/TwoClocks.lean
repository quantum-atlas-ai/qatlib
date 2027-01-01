/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.PartialReadout
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform approximation of the full measured time course

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m p k : ℕ} {R : Finset (Label m)} {F : Finset (Vertex m)}
variable {a b c t γ δ ε β : ℝ} {i : Label m} {v : Vertex m} {x y : Vec m}

variable {r s : ℝ}

/-- Probability obtained by running each pulse for the specified fraction
of its nominal duration. -/
def sample (F : Finset (Vertex m)) (p k : ℕ) (a b r s : ℝ) :=
  partialChance F a b (r*firstTime m p k) (s*lastTime m k)

/-- Limiting probability of both pulses in normalized time. -/
def profile (r s : ℝ) :=
  Real.sin (r*(Real.pi/2))^2 * Real.sin (s*(Real.pi/2))^2

/-- The unit square parameterizes the two physical intervals. -/
theorem fraction (ht : 0 ≤ t) (hr : r ∈ Icc (0:ℝ) 1) : r*t ∈ Icc 0 t :=
  ⟨mul_nonneg hr.1 ht,mul_le_of_le_one_left ht hr.2⟩

/-- Passing from an amplitude estimate to the measured probability. -/
theorem sine_probability (hx : ‖x‖ = 1) (hz : |‖op (oracle F) x‖- |Real.sin r| *
    (|Real.sin s|)| ≤ ε) :
    |chance F x - Real.sin r^2*Real.sin s^2| ≤ 2*ε := by
  have hp := (contract F x).trans_eq hx
  have hq := (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one r)).trans
    (Real.abs_sin_le_one s)
  rw [chance_eq,← sq_abs (Real.sin r),← sq_abs (Real.sin s),← mul_pow,sq_sub_sq,abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (by positivity))]
  exact mul_le_mul (by linarith) hz (abs_nonneg _) (by norm_num)

/-- A single explicit bound works for all fractional stopping times. -/
theorem Layout.sample_bound (h : Layout R F k) (hm : 0 < m) (hp : 0 < R.card)
    (hk : 0 < k) (ha : Near k (m*a)) (b : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    |sample F R.card k a b r s - profile r s| ≤ 2*jointLoss m R.card k a b := by
  have ht := h.partial_amplitude hm hp hk ha b (fraction (firstTime_nonneg _ _ _) hr)
    (fraction (by unfold lastTime ρ; positivity) hs)
  rw [mul_left_comm _ r,first_clock hm hp,mul_left_comm _ s,last_clock hm hk] at ht
  refine sine_probability ?_ ht
  rw [walk_norm (generator_hermitian _ _),walk_norm (generator_hermitian _ _),start_norm hm]

variable {g u : ℕ → ℝ} {f : (m : ℕ) → Finset (Vertex m)}

/-- The bound vanishes throughout both tuned rate windows. -/
theorem joint_limit (p : ℕ) (hg : Tuned (firstCenter k) g) (hu : Tuned 1 u) :
    Tendsto (fun m => 2*jointLoss m p k (g m) (u m)) atTop (𝓝 0) := by
  have h₀ := ((rho_limit.const_mul (Real.pi/2*ρ k)).add (rho_limit.pow 2)).mul_const
    (1+Real.sqrt ((p:ℝ)*k))
  have h₁ := (hu.final_limit k).add (rho_limit.const_mul (Real.sqrt k))
  simpa only [jointLoss,shortLoss,lastCoupling,show (0:ℝ)^2 = 0 by norm_num,
    mul_zero,zero_mul,zero_add] using (((hg.path_limit p).add h₀).add h₁).const_mul 2

/-- The limit holds simultaneously for the entire two-clock surface,
so it includes the actual trace along the bottom and right edges. -/
theorem Arranged.profile (h : Arranged p k f) (hp : 0 < p) (hk : 0 < k)
    (hg : Tuned (firstCenter k) g) (hu : Tuned 1 u) (ha : 0 < a) :
    ∀ᶠ m in atTop, ∀ r ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1,
      |sample (f m) p k (g m) (u m) r s - profile r s| < a := by
  filter_upwards [h,hg.near hk,(joint_limit p hg hu).eventually_lt_const ha,
    eventually_gt_atTop 0] with m he ht hz hm
  obtain ⟨R,rfl,hr⟩ := he
  exact fun _ hs _ hs' => (hr.sample_bound hm hp hk ht _ hs hs').trans_lt hz

end Qatlib.Papers.WongMultimark16.Search.Physical
