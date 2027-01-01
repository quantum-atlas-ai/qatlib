/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform overlap estimates between nearby finite-spin eigenstates

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {P : Doublet n a} {Q : Doublet n b}

/-- Rewrite the equation at b with the centered change in the potential. -/
theorem State.drift (h : State n b E g) (a : ℝ) (f : ℕ → ℝ) :
    mix n a g f-(E-0.25*(b-a))*dot n g f = -(b-a)*dot n (change n g) f := by
  have hd := mix_shift n a b g f
  rw [mix_comm n b,h.2,exchange n f g] at hd
  linarith only [hd]

/-- A residual of size proportional to the parameter change forces a
quadratic bound on the missing mass. -/
theorem residual_loss (hu : 0 ≤ u) (hx : 0.218*u ≤ -x*y) (hy : y^2 ≤ 0.75^2*u) :
    u ≤ (3.45*x)^2 := by
  rcases hu.eq_or_lt with h|h
  · exact h.ge.trans (sq_nonneg _)
  have hc := pow_le_pow_left₀ (by positivity) hx 2
  rw [mul_pow,mul_pow,neg_sq] at hc
  apply le_of_mul_le_mul_right _ h
  linarith only [hc,mul_le_mul_of_nonneg_left hy (sq_nonneg x),
    mul_nonneg (sq_nonneg x) h.le]

/-- Projection on the perturbed eigenline loses at most a quadratic amount of mass. -/
theorem Regular.loss (h : Regular P) (h' : Regular Q) (q : Bool) :
    mass₁ n (away n (P.vec q) (Q.vec q)) ≤ (3.45*(b-a))^2 := by
  let L := Q.val q-0.25*(b-a)
  have hl : |L-P.val q| ≤ 0.002 := by
    have ht := band_diameter h.band h'.band
    have hs := abs_le.mp ((h.close h' q).trans ht)
    obtain ⟨hx,hy⟩ := abs_le.mp ht
    unfold L
    exact abs_le.mpr ⟨by linarith only [hs.1,hx,hy],by linarith only [hs.2,hx,hy]⟩
  obtain ⟨g,ho,hg,hr⟩ := h.barrier hl (away_orth (P.unit q) (Q.vec q))
  have he : dot n g (P.vec q) = 0 := (exchange _ _ _).trans ho
  rw [away,mix_sub,mix_scale,(P.state q).2,dot_sub,dot_scale,he,mul_zero,mul_zero,
    sub_zero,sub_zero,mix_comm,exchange n g (Q.vec q)] at hr
  rw [away] at hg
  rw [← hg] at hr
  have hh : mix n a (Q.vec q) g-L*dot n (Q.vec q) g =
      -(b-a)*dot n (change n (Q.vec q)) g := (Q.state q).drift a g
  rw [hh] at hr
  rw [away,← hg]
  exact residual_loss (mass_nn _ _) hr ((cauchy _ _ _).trans
    (mul_le_mul_of_nonneg_right (h'.probe_bound q) (mass_nn _ _)))

/-- The overlap does not vanish, with considerable room for normalization. -/
theorem Regular.overlap (h : Regular P) (h' : Regular Q) (q : Bool) :
    0.9999 ≤ dot n (P.vec q) (Q.vec q)^2 := by
  have ht := h.loss h' q
  rw [away_mass (P.unit _),Q.unit,mul_pow] at ht
  have hh := pow_le_pow_left₀ (abs_nonneg _) (band_diameter h.band h'.band) 2
  rw [sq_abs] at hh
  linarith only [ht,hh]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
