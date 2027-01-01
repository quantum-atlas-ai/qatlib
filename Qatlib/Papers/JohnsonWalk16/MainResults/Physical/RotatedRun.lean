/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Propagation
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Propagation of the Fig. 7 approximation through measurement

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Basis

open BasisExact CubicSpectrum
variable {n : ℕ} {w : JohnsonVertex n 3} {γ t : ℝ}

open BasisChange

/-- Error budget for the two separate approximations of Section 2.4. -/
def budget (n : ℕ) : ℝ := 2*ρ (n.choose 3) + clock n *
  ‖cx (changed (gammaC n) n) - cx (HprimeLead (gammaC n) n)‖

/-- Both error terms vanish, even with the time factor included. -/
theorem budget_limit : Tendsto budget atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => ρ (n.choose 3)) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => 4*ρ n / n) atTop (𝓝 0) :=
      (rho_limit.const_mul 4).div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero' ?_ ((eventually_ge_atTop 6).mono fun n hn => overlap_le hn) h
    exact (eventually_ge_atTop 6).mono fun n hn => (rho_pos (Nat.choose_pos (by omega))).le
  have e := (hs.const_mul 2).add accumulated
  rw [mul_zero,add_zero] at e
  exact e

/-- The state-space error is controlled simultaneously for every
measurement time between zero and the stopping time. -/
theorem rotated_state (hn : 6 ≤ n) (w : JohnsonVertex n 3) (ht : t ∈ Icc 0 (clock n)) :
    ‖walk (cx (changed (gammaC n) n)) t (prepared w) -
      walk (cx (HprimeLead (gammaC n) n)) t (ket 1)‖ ≤ budget n := by
  obtain ⟨ha,hb⟩ := hermitians (by exact_mod_cast hn : (6:ℝ) ≤ n) (gammaC n)
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (walk (cx (changed (gammaC n) n)) t (ket 1)) _).trans ?_
  rw [← map_sub,walk_norm ha]
  exact add_le_add (input_error hn w) ((perturb ha hb ht.1 (ket_norm 1)).trans
    (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)))

/-- Actual success probability in the truncated Fig. 7a walk,
initialized at r, keeping all four components in its evolution. -/
def surrogate (n : ℕ) (t : ℝ) :=
  ‖walk (cx (HprimeLead (gammaC n) n)) t (ket 1) 0‖^2

/-- Uniform error compared with the exact measurement, for any mark. -/
theorem rotated_probability (hn : 6 ≤ n) (w : JohnsonVertex n 3) (ht : t ∈ Icc 0 (clock n)) :
    |surrogate n t - hit w (gammaC n) t| ≤ 2*budget n := by
  have hb := (hermitians (by exact_mod_cast hn : (6:ℝ) ≤ n) (gammaC n)).2
  have hu := (walk_norm hb t (ket 1)).trans (ket_norm _)
  have hv := (hit_bounds (by omega) w (gammaC n) t).2
  rw [changed_hit hn] at hv ⊢
  have he := rotated_state hn w ht
  rw [norm_sub_rev] at he
  exact probability 0 hu rfl (by nlinarith only [hv]) he

/-- The four-coordinate approximation used by the author has the same
limiting success as the complete physical experiment. -/
theorem rotated_success : Tendsto (fun n => surrogate n (clock n)) atTop (𝓝 1) := by
  have he : Tendsto (fun n => 2*budget n + 64*Real.pi*ρ n) atTop (𝓝 0) := by
    simpa using (budget_limit.const_mul 2).add (rho_limit.const_mul (64*Real.pi))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ he
  filter_upwards [eventually_ge_atTop 6] with n hn
  obtain ⟨w⟩ := (connected (n:=n) (k:=3) (by omega)).nonempty
  rw [Real.norm_eq_abs]
  exact (abs_sub_le _ (hit w (gammaC n) (clock n)) _).trans
    (add_le_add (rotated_probability hn w ⟨(clock_pos hn).le,le_rfl⟩) (printed hn w))

end Basis

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
