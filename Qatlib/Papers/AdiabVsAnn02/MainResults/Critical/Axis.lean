/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Pair
public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.TerminalWindow
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushPhases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact local root splitting on the original bush path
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

/-- Effective system size including the extra occurrence of the root. -/
def N (n : ℕ) := (n:ℝ)+1

/-- Half-step coordinate, measured from the all-one leaf configuration. -/
def pos (n i : ℕ) := ((n:ℝ)-i+1/2)/N n

/-- Root longitudinal argument measured in units of the full size. -/
def argument (n i : ℕ) := pos n i-3/2/N n

/-- Classical transverse amplitude for an ordinary spin. -/
def span (u : ℝ) := √(u*(1-u))

/-- Positive square root giving the isolated root splitting per site. -/
def radial (s u : ℝ) := √((1-s)^2+(s*u)^2)

/-- Scaled root bias. -/
def bias (s u : ℝ) := s*u/radial s u

/-- The positive ratio of the two amplitudes in the local minimizing root vector. -/
def ratio (s u : ℝ) := (radial s u-s*u)/(1-s)

/-- The scalar potential after minimizing over the root spin, in physical units per site. -/
def valley (s u : ℝ) := 1-s+(s*u-radial s u)/2-(1-s)*span u

/-- The order-one term induced by the two size corrections in the physical path. -/
def shift (s u : ℝ) := s/4-(1-s)/2+3*s/4*bias s u

/-- The size parameter never vanishes. -/
theorem size_pos (n : ℕ) : 0 < N n := by unfold N; positivity

/-- Every physical grid point is strictly interior. -/
theorem pos_range (hi : i ≤ n) : pos n i ∈ Set.Ioo (0:ℝ) 1 := by
  have hh : (i:ℝ) ≤ n := by exact_mod_cast hi
  have he := size_pos n
  exact ⟨div_pos (by linarith only [hh]) he,(div_lt_one he).mpr
    (by unfold N;linarith only [Nat.cast_nonneg (α := ℝ) i])⟩

/-- The root argument has the correct integer normalization. -/
theorem argument_eq (n i : ℕ) : N n*argument n i = (n:ℝ)-i-1 := by
  rw [argument,pos,mul_sub,mul_div_cancel₀ _ (size_pos n).ne',mul_div_cancel₀ _ (size_pos n).ne']
  ring

/-- The transverse amplitude is positive inside the unit interval. -/
theorem span_pos (hu : u ∈ Set.Ioo (0:ℝ) 1) : 0 < span u :=
  sqrt_pos.mpr (mul_pos hu.1 (sub_pos.mpr hu.2))

/-- Exact square of the spin amplitude on the physical interval. -/
theorem span_sq (hu : u ∈ Set.Icc (0:ℝ) 1) : span u^2 = u*(1-u) :=
  sq_sqrt (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))

/-- Exact local spectral discriminant. -/
theorem radial_sq (s u : ℝ) : radial s u^2 = (1-s)^2+(s*u)^2 := sq_sqrt (by positivity)

/-- The root splitting dominates the transverse parameter. -/
theorem radial_lower (s u : ℝ) : 1-s ≤ radial s u :=
  le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

/-- The longitudinal contribution is strictly smaller in the open path. -/
theorem radial_strict (hs : s < 1) (u : ℝ) : |s*u| < radial s u := by
  have hh := sq_pos_of_pos (sub_pos.mpr hs)
  exact (sq_lt_sq₀ (abs_nonneg _) (show 0 ≤ radial s u from sqrt_nonneg _)).mp
    (by rw [sq_abs,radial_sq];linarith only [hh])

/-- Strict positivity of both local root amplitudes. -/
theorem ratio_pos (hs : s < 1) (u : ℝ) : 0 < ratio s u :=
  div_pos (sub_pos.mpr ((le_abs_self _).trans_lt (radial_strict hs u))) (sub_pos.mpr hs)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
