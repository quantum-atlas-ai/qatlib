/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Lipschitz control of every fixed raw moment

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

variable {A B D : ℕ → ℝ} {P : Doublet n a} {Q : Doublet m b}


/-- Diagonal expectation differences are linear in the distance to the
eigenline, provided the tested power has bounded norm on both vectors. -/
theorem compare_moment (hf : mass₁ n f = 1) (hg : mass₁ n g = 1)
    (hF : mass₁ n (times n k f) ≤ normCap k^2)
    (hG : mass₁ n (times n k g) ≤ normCap k^2)
    (hε : ε ∈ Set.Icc (0:ℝ) 0.5) (he : mass₁ n (away n f g) ≤ ε^2) :
    |moment n k f-moment n k g| ≤ 4*normCap k*ε := by
  have hm := he
  rw [away_mass hf,hg] at hm
  have hc : 0.5 ≤ dot n f g^2 := by
    linarith only [hm,pow_le_pow_left₀ hε.1 hε.2 2]
  have ht : mass₁ n (away n g f) ≤ ε^2 := by
    rw [away_mass hg,hf,exchange n g f]
    exact hm
  have hp := norm_pos k
  have hx := dot_le hε.1 hp.le ht hG
  have hy := dot_le hε.1 hp.le he hF
  rw [show 4*normCap k*ε = 2*(ε*normCap k+ε*normCap k) by ring]
  apply recover_bound (add_nonneg (mul_nonneg hε.1 hp.le) (mul_nonneg hε.1 hp.le)) hc
  rw [moment_difference]
  exact sq_le_sq.mpr (((abs_sub _ _).trans (add_le_add hx hy)).trans (le_abs_self _))

/-- Changing detuning at fixed spin length changes a moment by at most a
constant times the step, with no choice of coherent vector phases. -/
theorem Regular.compare {D : Doublet n b} (h : Regular P) (hd : Regular D) (q : Bool) (k : ℕ) :
    |moment n k (P.vec q)-moment n k (D.vec q)| ≤ 14*normCap k* |b-a| := by
  have ht : 3.45* |b-a| ∈ Set.Icc (0:ℝ) 0.5 :=
    ⟨by positivity,by linarith only [band_diameter h.band hd.band]⟩
  have he := h.loss hd q
  rw [mul_pow,← sq_abs (b-a),← mul_pow] at he
  refine (compare_moment (P.unit _) (D.unit _) (h.position q k) (hd.position q k)
    ht he).trans ?_
  linarith only [mul_nonneg (norm_pos k).le (abs_nonneg (b-a))]

/-- The exact change of raw moments due to the size-dependent coordinate
coefficients when the occupations agree. -/
theorem Regular.transported (h : Regular P) (hn : n ≤ m)
    (hf : Dual n f (P.vec q)) (hs : Short (n+1) f) (hg : Dual m f g) (k : ℕ) :
    |moment m k g-moment n k (P.vec q)| ≤ cap (rateBound envelope k)/N n := by
  have hr := ((h.major hf hs).power_rate hn k).unscale m
  have hu : mass₁ m f ≤ (1:ℝ)^2 := by rw [← hg.mass,larger_unit hn hf hs hg,one_pow]
  have he := dot_le (div_pos (cap_pos _) (size_pos n)).le zero_le_one hr hu
  rw [sub_dot,mul_one,exchange m (power n k f),dot_extend hn (short_power hs k),exchange n f] at he
  rwa [moment,moment,dot_dual (power_dual hg k) hg,dot_dual (power_dual hf k) hf]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
