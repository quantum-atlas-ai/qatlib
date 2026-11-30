/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Energy bound for a forced quadratic path

The proof of [LiEtAl2026NonlinearSDE], Lemma 22, is pathwise after fixing the forcing.
The real inner product represents the real part of the paper's weighted inner product.
Separate one-sided estimates for the linear and quadratic terms give the paper's
growth rate, and a uniform bound on the forcing on the interval gives its energy
envelope. The comparison includes the zero growth rate through the Grönwall formula.

[Versioned source](https://arxiv.org/html/2603.12398v1)
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.NonlinearSDE26.StochSimulation

open Set
open scoped InnerProductSpace

/-- A scalar energy with derivative at most `κ u + g` is bounded by the solution
of the corresponding constant-coefficient equation started at the same value. -/
theorem energy_le_gronwall (u rate : ℝ → ℝ) (T κ g : ℝ)
    (hderiv : ∀ s ∈ Icc 0 T, HasDerivAt u (rate s) s)
    (hrate : ∀ s ∈ Icc 0 T, rate s ≤ κ * u s + g)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    u t ≤ gronwallBound (u 0) κ g t := by
  let bound := gronwallBound (u 0) κ g
  let w (s : ℝ) := Real.exp (-κ * s) * (u s - bound s)
  have hw s (hs : s ∈ Icc 0 T) :
      HasDerivAt w (Real.exp (-κ * s) * (rate s - κ * u s - g)) s := by
    have he : HasDerivAt (fun y => Real.exp (-κ * y)) (Real.exp (-κ * s) * (-κ)) s := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id s).const_mul (-κ)).exp
    have hb : HasDerivAt bound (κ * bound s + g) s :=
      hasDerivAt_gronwallBound (u 0) κ g s
    have hm := he.mul ((hderiv s hs).sub hb)
    change HasDerivAt w (Real.exp (-κ * s) * (-κ) * (u s - bound s) +
      Real.exp (-κ * s) * (rate s - (κ * bound s + g))) s at hm
    convert hm using 1
    ring
  have ha : AntitoneOn w (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · exact fun s hs => (hw s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hw s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hw s (interior_subset hs)).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hrate s (interior_subset hs)])
  have hle := ha ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  have hzero : w 0 = 0 := by simp [w, bound, gronwallBound_x0]
  rw [hzero] at hle
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hle (Real.exp_pos _))

/-- Young's inequality with the positive scaling used for the driving force. -/
private theorem twice_mul_le_weighted_squares (γ a b : ℝ) (hγ : 0 < γ) :
    2 * a * b ≤ γ * a ^ 2 + b ^ 2 / γ := by
  have h : 2 * a * b - γ * a ^ 2 ≤ b ^ 2 / γ :=
    (le_div_iff₀ hγ).mpr (by nlinarith [sq_nonneg (γ * a - b)])
  linarith

/-- A forced quadratic path satisfies the energy bound of Lemma 22 when the two
one-sided estimates and a uniform forcing bound hold along that path. The parameters
`μ` and `β` describe the respective linear and quadratic contributions. -/
theorem quadratic_path_energy_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x force : ℝ → E) (A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] E)
    (T μ β γ S : ℝ) (hγ : 0 < γ)
    (hpath : ∀ s ∈ Icc 0 T, HasDerivAt x (A (x s) + B (x s) (x s) + force s) s)
    (hlinear : ∀ s ∈ Icc 0 T, ⟪x s, A (x s)⟫_ℝ ≤ μ * ‖x s‖ ^ 2)
    (hquadratic : ∀ s ∈ Icc 0 T, ⟪x s, B (x s) (x s)⟫_ℝ ≤ β * ‖x s‖ ^ 2)
    (hforce : ∀ s ∈ Icc 0 T, ‖force s‖ ≤ S) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖x t‖ ^ 2 ≤ gronwallBound (‖x 0‖ ^ 2) (2 * μ + 2 * β + γ) (S ^ 2 / γ) t := by
  let rate (s : ℝ) := 2 * ⟪x s, A (x s) + B (x s) (x s) + force s⟫_ℝ
  refine energy_le_gronwall (fun s => ‖x s‖ ^ 2) rate T _ _ ?_ ?_ t ht
  · intro s hs
    exact (hpath s hs).norm_sq
  · intro s hs
    have hnorm : ‖force s‖ ^ 2 ≤ S ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hforce s hs) 2
    have hquot := div_le_div_of_nonneg_right hnorm hγ.le
    have hcs := mul_le_mul_of_nonneg_left (real_inner_le_norm (x s) (force s))
      (show (0 : ℝ) ≤ 2 by norm_num)
    have hy := twice_mul_le_weighted_squares γ ‖x s‖ ‖force s‖ hγ
    dsimp only [rate]
    rw [inner_add_right, inner_add_right]
    nlinarith [hlinear s hs, hquadratic s hs]

end Qatlib.Papers.NonlinearSDE26.StochSimulation
