/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.HalfInitial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Alignment by a phase of modulus one

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults


namespace Phase

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {a b v : E} {d : ℝ}

omit [NormedSpace ℂ E] in
/-- Intermediate vector form of the triangle inequality. -/
theorem triangle (x y z : E) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

/-- Every scalar has a unit phase, with an arbitrary choice at zero. -/
theorem polar (z : ℂ) : ∃ c : ℂ, ‖c‖ = 1 ∧ z = (‖z‖:ℂ) * c := by
  by_cases hz : z = 0
  · exact ⟨1,norm_one,by simp [hz]⟩
  have hn : (‖z‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  refine ⟨z/(‖z‖:ℂ),?_,(mul_div_cancel₀ z hn).symm⟩
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,div_self (norm_ne_zero_iff.mpr hz)]

/-- For unit vectors, normalizing the coefficient costs at most a factor of two. -/
theorem normalize (ha : ‖a‖ = 1) (hv : ‖v‖ = 1) (z : ℂ) (h : ‖a - z • v‖ ≤ d) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ‖a - c • v‖ ≤ 2*d := by
  obtain ⟨c,hc,he⟩ := polar z
  have hs : ‖z • v - c • v‖ ≤ d := by
    rw [← sub_smul,norm_smul,hv,mul_one]
    have hh := (abs_norm_sub_norm_le (z • v) a)
    rw [norm_smul,hv,mul_one,ha,norm_sub_rev] at hh
    rw [show z-c = ((‖z‖:ℂ)-1)*c by rw [sub_mul,one_mul,← he],
      norm_mul,hc,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    exact hh.trans h
  refine ⟨c,hc,?_⟩
  have ht := triangle a (z • v) (c • v)
  linarith

/-- Remove the common reference, keeping a single unit phase for comparison. -/
theorem align {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (ha : ‖a - z • v‖ ≤ d)
    (hb : ‖b - w • v‖ ≤ d) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ‖a - c • b‖ ≤ 2*d := by
  have hc : ‖z / w‖ = 1 := by rw [norm_div,hz,hw,div_one]
  refine ⟨z/w,hc,?_⟩
  have hn : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  have hl : ‖(z/w) • b - z • v‖ ≤ d := by
    have he : (z/w) • (b - w • v) = (z/w) • b - z • v := by
      rw [smul_sub,smul_smul,div_mul_cancel₀ _ hn]
    rw [← he,norm_smul,hc,one_mul]
    exact hb
  have ht := triangle a (z • v) ((z/w) • b)
  rw [norm_sub_rev (z • v)] at ht
  linarith

end Phase

end Qatlib.Papers.AdiabPower02.MainResults.Physical
