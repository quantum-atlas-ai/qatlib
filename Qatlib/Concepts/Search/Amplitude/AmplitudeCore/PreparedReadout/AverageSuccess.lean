/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Evolution.LchsSimulation.StaticLchs.FiniteTrigonometricSums
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-!
# Random powers of amplitude amplification

For initial success probability a, draw a power uniformly from 0 to m−1.
The trigonometric average is at least one quarter whenever m √a ≥ 1.
The proof includes probabilities near one and the endpoint a = 1.
It uses the finite cosine sum from [BoyerEtAl1998].

## References

* [Boyer et al., 1998][BoyerEtAl1998]
-/

set_option autoImplicit false
noncomputable section

open Real Qatlib.Concepts.LchsSimulation.StaticLchs

namespace Qatlib.Concepts.AmplitudeCore.CountedPower

/-- Mean squared amplitude of the first m odd multiples of an angle. -/
def meanSuccess (θ : ℝ) (m : ℕ) : ℝ :=
  (∑ j ∈ Finset.range m, sin ((2*(j:ℝ)+1)*θ)^2)/m

/-- The trigonometric sum for interior angles [BoyerEtAl1998]. -/
theorem meanSuccess_eq {θ : ℝ} {m : ℕ} (hm : 0 < m) (hs : sin (2*θ) ≠ 0) :
    meanSuccess θ m = 1/2 - sin (4*m*θ)/(4*m*sin (2*θ)) := by
  have hc (j : ℕ) : sin ((2*(j:ℝ)+1)*θ)^2 =
      1/2 - cos ((2*j+1)*(2*θ))/2 := by
    rw [show (2*(j:ℝ)+1)*(2*θ) = 2*((2*(j:ℝ)+1)*θ) by ring, cos_two_mul]
    nlinarith [sin_sq_add_cos_sq ((2*(j:ℝ)+1)*θ)]
  unfold meanSuccess
  simp_rw [hc]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    show (∑ j ∈ Finset.range m, cos ((2*j+1)*(2*θ))/2) =
      (∑ j ∈ Finset.range m, cos ((2*j+1)*(2*θ)))/2 by
        simp only [div_eq_mul_inv, Finset.sum_mul], cosine_odd_sum _ _ hs, show 2*(m:ℝ)*(2*θ)=4*m*θ by ring]
  field_simp
  ring

/-- A certain event stays certain under every power. -/
theorem meanSuccess_half_pi {m : ℕ} (hm : 0 < m) : meanSuccess (π/2) m = 1 := by
  have he (j : ℕ) : sin ((2*(j:ℝ)+1)*(π/2))^2 = 1 := by
    rw [show (2*(j:ℝ)+1)*(π/2) = π/2+j*π by ring, sin_add_nat_mul_pi,
      sin_pi_div_two, mul_one, ← pow_mul, mul_comm j 2, pow_mul]
    norm_num
  unfold meanSuccess
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, div_self (by positivity)]

private theorem sin_nonpos_near_top {θ : ℝ} {m : ℕ}
    (ht : π/4 ≤ θ) (hu : θ ≤ π/2) (hm : (m:ℝ)*sin (2*θ) ≤ 1) :
    sin (4*m*θ) ≤ 0 := by
  have hs := Real.mul_le_sin (x := π-2*θ) (by linarith) (by linarith)
  rw [Real.sin_pi_sub] at hs
  have h := (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) m)).trans hm
  have he : (m:ℝ)*(2*(π-2*θ)) ≤ π := by
    apply (div_le_one Real.pi_pos).mp
    convert! h using 1
    ring
  have hb := Real.sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ (m:ℝ)*(2*(π-2*θ)) from mul_nonneg (by positivity) (by linarith)) he
  rw [show (m:ℝ)*(2*(π-2*θ)) = -(4*m*θ)+(2*m:ℕ)*π by push_cast; ring,
    Real.sin_add_nat_mul_pi, pow_mul, Real.sin_neg] at hb
  simpa using hb

/-- A lower bound on the initial amplitude alone suffices, even when the
success probability may be arbitrarily close to one. -/
theorem meanSuccess_ge_quarter {a : ℝ} {m : ℕ} (ha : 0 < a) (hu : a ≤ 1)
    (hm : 1 ≤ (m:ℝ)*√a) : 1/4 ≤ meanSuccess (arcsin √a) m := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by intro h; norm_num [h] at hm)
  rcases hu.eq_or_lt with rfl | hu
  · rw [sqrt_one, arcsin_one, meanSuccess_half_pi hm0]
    norm_num
  let θ := arcsin √a
  have h0 : 0 < θ := arcsin_pos.mpr (sqrt_pos.mpr ha)
  have h1 : θ < π/2 := arcsin_lt_pi_div_two.mpr (by rw [sqrt_lt' (by norm_num)]; simpa using hu)
  have hs : sin θ = √a := sin_arcsin (by linarith [sqrt_nonneg a])
    (by rw [sqrt_le_iff]; exact ⟨by norm_num, by simpa using hu.le⟩)
  have hp : 0 < sin (2*θ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  change 1/4 ≤ meanSuccess θ m
  rw [meanSuccess_eq hm0 hp.ne']
  suffices h : sin (4*m*θ)/(4*m*sin (2*θ)) ≤ 1/4 by linarith
  rw [div_le_iff₀ (by positivity)]
  by_cases hv : 1 ≤ (m:ℝ)*sin (2*θ)
  · linarith [Real.sin_le_one (4*m*θ)]
  have ht : π/4 ≤ θ := by
    by_contra! hh
    have hl : sin θ ≤ sin (2*θ) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [hs] at hl
    exact hv (hm.trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)))
  exact (sin_nonpos_near_top ht h1.le (le_of_not_ge hv)).trans (by positivity)

end Qatlib.Concepts.AmplitudeCore.CountedPower
