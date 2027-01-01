/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TrackingPolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Layer estimates for the q = 3 tracking problem

The common factor 8/n³ rescales energy comparisons only. Physical
time will refer to the unscaled Hamiltonian of Eq. (20). Both the
integer triple counts and the displacement of neighboring weights
are kept in the layer bounds.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking

open Real Tunneling Multiplicity
variable {n w : ℕ}

/-- The energy scale of Eq. (24). -/
def scale (n : ℕ) := 8/(n:ℝ)^3

/-- Fraction of sites equal to one at Hamming layer w. -/
def position (n w : ℕ) := (w:ℝ)/n

/-- Exact correction for distinct sites in the driver. -/
def factor (n : ℕ) := (1-1/(n:ℝ))*(1-2/(n:ℝ))

/-- A single bound for both neighboring couplings divided by n. -/
def radius (n w : ℕ) := √(position n w*(1-position n w)+1/(n:ℝ))

/-- Lower comparison for the kinetic energy at this layer. -/
def kineticLayer (n w : ℕ) := factor n * (2-4*radius n w)

/-- Exact diagonal energy in the common units. -/
def problemLayer (n w : ℕ) := scale n * cost13 3 n w

/-- A valid layer has a position in the unit interval. -/
theorem position_bounds (hn : 0 < n) (hw : w ≤ n) :
    position n w ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (by positivity) (by positivity),
    (div_le_one (by positivity : (0:ℝ) < n)).mpr (by exact_mod_cast hw)⟩

/-- The finite correction is close to one on the chosen tail. -/
theorem factor_bounds (hn : 1000000 ≤ n) : factor n ∈ Set.Icc (99999/100000:ℝ) 1 := by
  have hp : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : 0 ≤ 1/(n:ℝ) := by positivity
  have h₂ : 1/(n:ℝ) ≤ 1/1000000 := by gcongr
  unfold factor
  have ht : 2/(n:ℝ) = 2*(1/n:ℝ) := by ring
  rw [ht]
  constructor <;> nlinarith

private theorem inverse_bounds (hn : 1000000 ≤ n) :
    1/(n:ℝ) ∈ Set.Icc (0:ℝ) (1/1000000) := by
  have hp : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨by positivity,by gcongr⟩

/-- Pointwise comparison between the true diagonal and the cubic
for a valid layer. -/
theorem problem_correction (hn : 1000000 ≤ n) (hw : w ≤ n) :
    problemLayer n w ∈ Set.Icc (gSym 3 (position n w)-1/50000) (gSym 3 (position n w)) := by
  have hp : 0 < n := by omega
  have hf : problemLayer n w =
      gSym 3 (position n w) - scale n * correction 3 n w := by
    rw [problemLayer,scaled_identity _ hp,scaledCost,position,scale]
    push_cast
    field_simp
    norm_num
  have hc := correction_bounds 3 hw
  have hs : 0 ≤ scale n := by unfold scale; positivity
  have he : scale n * correction 3 n w ≤ 1/50000 := by
    apply (mul_le_mul_of_nonneg_left hc.2 hs).trans
    unfold scale
    push_cast
    field_simp
    linarith [show (1000000:ℝ) ≤ n by exact_mod_cast hn]
  rw [hf]
  exact ⟨sub_le_sub_left he _,sub_le_self _ (mul_nonneg hs hc.1)⟩

/-- The scaled cost observable is uniformly bounded at every layer. -/
theorem problem_bounds (hn : 1000000 ≤ n) (hw : w ≤ n) :
    problemLayer n w ∈ Set.Icc (0:ℝ) 18 := by
  have hp : 0 < n := by omega
  have hu := position_bounds hp hw
  have ha := hu.1
  have hb := hu.2
  have hc := sub_nonneg.mpr hb
  have hd : 1-position n w ≤ 1 := sub_le_self _ ha
  constructor
  · have hh : 0 ≤ cost13 3 n w := by
      rcases Nat.eq_zero_or_pos w with h|h
      · rw [h,cost13_zero]
      exact (Annealing.cost_positive (by omega) le_rfl h hw).le
    unfold problemLayer scale
    positivity
  · apply (problem_correction hn hw).2.trans
    unfold gSym
    calc
      _ ≤ 4*3*(1:ℝ)*1^2+4*1^2*1+4/3*1^3 := by gcongr
      _ ≤ _ := by norm_num

/-- Comparison on the right side, including n odd. -/
theorem right_layer (hn : 1000000 ≤ n) (hw : w ≤ n) (hc : cut n < w) :
    33/25 ≤ problemLayer n w := by
  have hp : 0 < n := by omega
  have hu : 37/80 ≤ position n w := by
    unfold cut at hc
    rw [position,le_div_iff₀ (by positivity)]
    linarith [show (37:ℝ)*n ≤ 80*w by exact_mod_cast (show 37*n ≤ 80*w by omega)]
  linarith only [(problem_correction hn hw).1,right_support hu]

/-- Left-layer bounds on both the kinetic energy and its weighted
sum with the diagonal of the cost. -/
theorem left_layer (hn : 1000000 ≤ n) (hw : w ≤ n) (hc : w ≤ cut n) :
    3/1000 ≤ kineticLayer n w ∧ 93/50 ≤ 13/10*kineticLayer n w + 17/20*problemLayer n w := by
  have hp : 0 < n := by omega
  have hu : position n w ≤ 37/80 := by
    unfold cut at hc
    rw [position,div_le_iff₀ (by positivity)]
    linarith [show (80:ℝ)*w ≤ 37*n by exact_mod_cast (show 80*w ≤ 37*n by omega)]
  have hu' := (position_bounds hp hw).1
  have hv := inverse_bounds hn
  have hh : radius n w ≤ 499/1000 := by
    unfold radius
    apply sqrt_le_iff.mpr
    refine ⟨by norm_num,?_⟩
    have he : 3/80 ≤ 1/2-position n w := by linarith
    linarith only [hv.2,pow_le_pow_left₀ (by norm_num) he 2]
  have hf := (factor_bounds hn).1
  have he := mul_le_mul_of_nonneg_right hf (by linarith : 0 ≤ 2-4*radius n w)
  unfold kineticLayer
  constructor
  · linarith only [he,hh]
  · have hs := left_support ⟨hu',hu⟩ hv
    unfold radius at he ⊢
    linarith only [he,hs,(problem_correction hn hw).1,
      sqrt_nonneg (position n w*(1-position n w)+1/(n:ℝ))]

/-- A coarse kinetic lower bound suffices away from the left side. -/
theorem kinetic_floor (hn : 1000000 ≤ n) (w : ℕ) : -2 ≤ kineticLayer n w := by
  have hv := inverse_bounds hn
  have hr : radius n w ≤ 1 := by
    apply sqrt_le_iff.mpr
    exact ⟨zero_le_one,by linarith [sq_nonneg (position n w-1/2),hv.2]⟩
  have hf := factor_bounds hn
  have hp : 0 ≤ factor n := (by norm_num : (0:ℝ) ≤ 99999/100000).trans hf.1
  rw [kineticLayer]
  linarith only [hf.2,mul_le_mul_of_nonneg_left hr hp]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking
