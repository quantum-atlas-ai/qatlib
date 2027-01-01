/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Levels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Global control of the square-root remainder for the moving root field
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}

/-- The norm of the local field never grows faster than its longitudinal increment. -/
theorem radial_increment (hs : s < 1) (u v : ℝ) :
    radial s v ≤ radial s u+|s*(v-u)| := by
  have hh := (radial_strict hs u).le
  have hn : 0 ≤ radial s u := (abs_nonneg _).trans hh
  have ht : s*u*(s*(v-u)) ≤ radial s u*|s*(v-u)| :=
    (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_right hh (abs_nonneg _))
  apply (sq_le_sq₀ (show 0 ≤ radial s v from sqrt_nonneg _) (add_nonneg hn (abs_nonneg _))).mp
  rw [add_sq,sq_abs,radial_sq,radial_sq]
  linarith only [ht]

/-- Uniform Lipschitz estimate for the splitting. -/
theorem radial_lip (hs : s < 1) (u v : ℝ) :
    |radial s v-radial s u| ≤ |s*(v-u)| := by
  have he := radial_increment hs v u
  rw [show s*(u-v) = -(s*(v-u)) by ring,abs_neg] at he
  exact abs_le.mpr ⟨by linarith only [he],by linarith only [radial_increment hs u v]⟩

/-- Signed second-order residual about a given local field. -/
def rest (s u v : ℝ) := radial s u*(radial s v-radial s u)-s*u*(s*(v-u))

/-- Exact remainder identity avoids differentiating the changing square root. -/
theorem rest_identity (s u v : ℝ) :
    2*rest s u v = (s*(v-u))^2-(radial s v-radial s u)^2 := by
  unfold rest
  linarith only [radial_sq s u,radial_sq s v]

/-- Uniform residual bound, with no dependence on the weight. -/
theorem rest_bounds (hs : s ∈ Set.Ico (0:ℝ) 1) (u v : ℝ) :
    0 ≤ rest s u v ∧ 2*rest s u v ≤ (v-u)^2 := by
  have he := pow_le_pow_left₀ (abs_nonneg _) (radial_lip hs.2 u v) 2
  rw [sq_abs,sq_abs] at he
  have hp := mul_le_mul_of_nonneg_right (pow_le_one₀ hs.1 hs.2.le (n := 2)) (sq_nonneg (v-u))
  constructor
  · linarith only [rest_identity s u v,he]
  rw [rest_identity,mul_pow]
  exact (sub_le_self _ (sq_nonneg _)).trans (hp.trans_eq (one_mul _))

/-- The leading variation of the ratio is explicit and its normalized
second-order remainder is nonnegative. -/
theorem ratio_residual (hs : s < 1) (u v : ℝ) :
    radial s u*(1-s)*(ratio s v-ratio s u)+s*(v-u)*(1-s)*ratio s u =
      rest s u v := by
  have he (w : ℝ) : (1-s)*ratio s w = radial s w-s*w :=
    mul_div_cancel₀ _ (sub_pos.mpr hs).ne'
  unfold rest
  linarith only [congrArg (fun z => radial s u*z) (he v),
    congrArg (fun z => (radial s u-s*(v-u))*z) (he u)]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
