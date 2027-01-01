/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushIterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A residual estimate preserving the ordered level and its eigenline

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


/-- Unit approximate eigenvector tested against arbitrary real columns.
Squaring avoids a separate normalization of zero test columns. -/
def Accurate (n : ℕ) (a E ε : ℝ) (f : ℕ → ℝ) : Prop :=
  mass₁ n f = 1 ∧ ∀ g, (mix n a g f-E*dot n g f)^2 ≤ ε^2*mass₁ n g

/-- Distance to the correct eigenspace is bounded by the residual with a
common constant for the ground and first excited states. -/
theorem Regular.error_mass (h : Regular P) (hl : |E-P.val q| ≤ 0.002)
    (hf : Accurate n a E ε f) :
    mass₁ n (away n (P.vec q) f) ≤ (5*ε)^2 := by
  let v := P.vec q
  let z := away n v f
  obtain ⟨g,ho,hg,hr⟩ := h.barrier hl (away_orth (P.unit q) f)
  have he : dot n g (P.vec q) = 0 := (exchange _ _ _).trans ho
  have hw : 0.218*mass₁ n z ≤ mix n a g f-E*dot n g f := by
    change 0.218*mass₁ n z ≤ mix n a g (f-dot n (P.vec q) f • P.vec q)-
      E*dot n g (f-dot n (P.vec q) f • P.vec q) at hr
    rwa [mix_sub,mix_scale,(P.state q).2,dot_sub,dot_scale,he,mul_zero,mul_zero,
      sub_zero,sub_zero] at hr
  have hm := mass_nn n z
  rcases hm.eq_or_lt with hh|hh
  · exact hh.ge.trans (sq_nonneg _)
  have ht := (pow_le_pow_left₀ (by positivity) hw 2).trans (hf.2 g)
  rw [mul_pow,hg] at ht
  change 0.218^2*mass₁ n z^2 ≤ ε^2*mass₁ n z at ht
  change mass₁ n z ≤ _
  apply le_of_mul_le_mul_right _ hh
  linarith only [ht,mul_nonneg (sq_nonneg ε) hh.le]

/-- Recover an absolute error from a nonvanishing overlap. -/
theorem recover_bound (he : 0 ≤ ε) (hc : 0.5 ≤ c^2)
    (h : (x*c)^2 ≤ ε^2) : |x| ≤ 2*ε := by
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2*ε)).mp
  rw [sq_abs]
  rw [mul_pow] at h
  linarith only [h,mul_le_mul_of_nonneg_left hc (sq_nonneg x),sq_nonneg ε]

/-- The same index has a nearby eigenvalue without any distinction of signs. -/
theorem Regular.error_level (h : Regular P) (hl : |E-P.val q| ≤ 0.002)
    (hf : Accurate n a E ε f) (he : ε ∈ Set.Icc (0:ℝ) 0.1) :
    |P.val q-E| ≤ 2*ε := by
  have ht := h.error_mass hl hf
  rw [away_mass (P.unit q),hf.1] at ht
  have hc : 0.5 ≤ dot n (P.vec q) f^2 := by
    linarith only [ht,pow_le_pow_left₀ he.1 he.2 2]
  apply recover_bound he.1 hc
  have hw := hf.2 (P.vec q)
  rw [P.unit,mul_one,P.eval,← sub_mul] at hw
  exact hw

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
