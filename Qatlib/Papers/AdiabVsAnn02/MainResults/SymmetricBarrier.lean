/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SymmetricPotential
public import Qatlib.Papers.AdiabVsAnn02.MainResults.FiniteEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An interval of forbidden weights for the symmetric problem

The cubic of Eq. (14) stays above its value at one half on the
entire interval [9/20,19/40], even at q = 3. Comparing with the
energy of the normalized uniform state in the exact matrix of
Eq. (20) leaves a uniform margin after the finite-size correction.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling

open Coherent Real Multiplicity
variable {n w q : ℕ}

/-- Layers at least d lattice sites inside the forbidden interval. -/
def Interior (n w d : ℕ) : Prop :=
  9*n+20*d ≤ 20*w ∧ 40*w+40*d ≤ 19*n

/-- Cut immediately after floor(37 n / 80), independent of parity. -/
def cut (n : ℕ) := 37*n/80

/-- Both sites adjacent to the cut are deep inside the interval.
The reflected left side lies strictly to the right of the cut. -/
theorem cut_inside (hn : 10000 ≤ n) :
    Interior n (cut n) (n/100) ∧ Interior n (cut n+1) (n/100) ∧ 2*cut n < n := by
  unfold Interior cut
  omega

/-- Both neighbors of an interior point lie one layer less deep. -/
theorem neighbors {d : ℕ} (h : Interior n w (d+1)) :
    0 < w ∧ w < n ∧ Interior n (w-1) d ∧ Interior n (w+1) d ∧ Interior n w 0 := by
  unfold Interior at *
  omega

/-- Difference of the two cubic energies with a margin uniform in q. -/
theorem cubic_margin {a x : ℝ} (ha : 3 ≤ a) (hl : 1/40 ≤ x) (hr : x ≤ 1/20) :
    gSym a (1/2-x) - gSym a (1/2) ≥ a/200 := by
  have hx : 0 ≤ x := by linarith
  have hu : 0 ≤ a := by linarith
  have hs : 1/5 ≤ 1/3-2*x-4*x^2 := by
    linarith [pow_le_pow_left₀ hx hr 2]
  unfold gSym
  linarith only [mul_le_mul_of_nonneg_right ha hx,
    mul_le_mul_of_nonneg_left hs (mul_nonneg hu hx),
    mul_le_mul_of_nonneg_left hl hu,pow_nonneg hx 3]

/-- The uniform trial state sees this energy at the problem endpoint. -/
def trial (q n : ℕ) := (n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)/8 * gSym q (1/2)

/-- The same trial state applies to the entire interpolation. -/
theorem uniform_mean (q n : ℕ) (s : ℝ) :
    mean (state n (π/2)) (symH q n s) = s*trial q n := by
  rw [symmetric_mean,effectivePotential,sin_pi_div_two,cos_pi_div_two,trial]
  ring

private theorem trial_upper (q : ℕ) (hn : 10000 ≤ n) :
    trial q n ≤ ((n:ℝ)/2)^3 * gSym q (1/2) := by
  have hn' : (10000:ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 ≤ gSym q (1/2) := gSym_nonneg _ (by positivity) _ (by norm_num) (by norm_num)
  apply mul_le_mul_of_nonneg_right _ hx
  nlinarith

private theorem margin_large (a b : ℝ) (ha : 3 ≤ a) (hb : 10000 ≤ b) :
    b^3/80000 + (a+2)/2*b^2 ≤ (b/2)^3 * (a/200) := by
  have hx : 0 ≤ b := by linarith
  have hy : 0 ≤ a := by linarith
  have he : b/80000 + (a+2)/2 ≤ b*a/1600 := by
    linarith only [ha,hb,mul_le_mul_of_nonneg_right ha hx,mul_le_mul_of_nonneg_left hb hy]
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg b)]

/-- The exact cumulative cost of Eq. (13) exceeds the trial energy
by at least n³/80000 throughout the forbidden interval. -/
theorem diagonal_margin (hq : 3 ≤ q) (hn : 10000 ≤ n) (hw : Interior n w 0) :
    trial q n + (n:ℝ)^3/80000 ≤ cost13 q n w := by
  unfold Interior at hw
  have hp : 0 < n := by omega
  have hb : 0 < (n:ℝ) := by positivity
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hn' : (10000:ℝ) ≤ n := by exact_mod_cast hn
  have hl : (9:ℝ)*n ≤ 20*w := by exact_mod_cast (show 9*n ≤ 20*w by omega)
  have hr : (40:ℝ)*w ≤ 19*n := by exact_mod_cast (show 40*w ≤ 19*n by omega)
  have hc := cubic_margin hq'
    (show 1/40 ≤ 1/2-(w:ℝ)/n by rw [le_sub_comm,div_le_iff₀ hb]; linarith)
    (show 1/2-(w:ℝ)/n ≤ 1/20 by rw [sub_le_comm,le_div_iff₀ hb]; linarith)
  rw [sub_sub_cancel] at hc
  rw [scaled_identity q hp,scaledCost]
  linarith only [trial_upper q hn,margin_large _ _ hq' hn',
    (correction_bounds q (by omega : w ≤ n)).2,
    mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ ((n:ℝ)/2)^3)]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling
