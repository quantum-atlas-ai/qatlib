/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.KnotLight13.TorusFamily.TorusKnotLocus
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Principal-power levels and the torus-knot locus

The polynomial locus in [Kedia2013TyingKnots] uses integral exponents.
Clearing a positive common denominator sends a principal-power level to
that locus. The principal logarithms determine exactly which winding
classes of the polynomial level satisfy the principal-power equality.
-/

@[expose] public section

namespace Qatlib.Papers.KnotLight13.TorusFamily

open Qatlib.Papers.KnotLight13.TorusFamily

/-- Clearing a positive common denominator of the principal power gives
the ordinary integral power. -/
theorem principal_power_clear_denominator (z : ℂ) (p d : ℕ) (hd : d ≠ 0) :
    (z ^ ((p : ℂ) / (d : ℂ))) ^ d = z ^ p := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  rw [← Complex.cpow_mul_nat, div_mul_cancel₀ _ hd', Complex.cpow_natCast]

/-- Equality of the two principal powers selects the logarithmic winding
classes divisible by the positive common denominator. -/
theorem principal_level_iff_log_winding {a b : ℂ}
    (ha : a ∈ Complex.slitPlane) (hb : b ∈ Complex.slitPlane)
    (p q d : ℕ) (hd : d ≠ 0) :
    a ^ ((p : ℂ) / (d : ℂ)) = b ^ ((q : ℂ) / (d : ℂ)) ↔
      ∃ k : ℤ, Complex.log a * (p : ℂ) =
        Complex.log b * (q : ℂ) + (d : ℂ) * (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero ha),
    Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hb), Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← mul_div_assoc, ← mul_div_assoc, div_eq_iff hd', add_mul,
      div_mul_cancel₀ _ hd'] at hk
    linear_combination hk
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← mul_div_assoc, ← mul_div_assoc, div_eq_iff hd', add_mul,
      div_mul_cancel₀ _ hd']
    linear_combination hk

/-- On the unit three-sphere, equality of the principal rational powers
with a positive common denominator implies polynomial torus-knot membership. -/
theorem mem_torus_knot_locus_of_principal_level {a b : ℂ} (p q d : ℕ) (hd : d ≠ 0)
    (hs : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1)
    (h : a ^ ((p : ℂ) / (d : ℂ)) = b ^ ((q : ℂ) / (d : ℂ))) :
    (a, b) ∈ unitTorusKnotLocus p q := by
  have hp := congrArg (fun z : ℂ => z ^ d) h
  rw [principal_power_clear_denominator _ _ _ hd, principal_power_clear_denominator _ _ _ hd] at hp
  exact ⟨hs, sub_eq_zero.mpr hp⟩

/-- A space-time point whose rational Bateman potentials agree at the two
principal powers maps to the corresponding integral torus-knot locus. -/
theorem rational_pair_mem_torus_knot_locus_of_principal_level
    (p q d : ℕ) (hd : d ≠ 0) (x y z t : ℝ)
    (h : rationalAlpha x y z t ^ ((p : ℂ) / (d : ℂ)) =
      rationalBeta x y z t ^ ((q : ℂ) / (d : ℂ))) :
    (rationalAlpha x y z t, rationalBeta x y z t) ∈ unitTorusKnotLocus p q := by
  apply mem_torus_knot_locus_of_principal_level p q d hd _ h
  simpa only [Complex.normSq_eq_norm_sq] using complex_rational_pair_unit x y z t

end Qatlib.Papers.KnotLight13.TorusFamily
