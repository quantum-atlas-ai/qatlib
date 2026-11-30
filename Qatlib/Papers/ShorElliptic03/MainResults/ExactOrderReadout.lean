/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exact-order Fourier readout for the discrete logarithm

[ProosZalka2003], Section 2.2.3, first analyzes the two Fourier transforms at
the exact order of the cyclic subgroup. Each outcome of the group register
selects an affine line. The transformed amplitudes give a uniform frequency
on the dual line, and modular division recovers the discrete logarithm
except at the zero frequency for prime order. This model uses exact
order-`q` Fourier transforms and does not include their gate synthesis or the
power-of-two approximation of Section 2.2.4.

* [Fixed source](https://arxiv.org/pdf/quant-ph/0301141v1#page=7)
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.ShorElliptic03.MainResults

open Finset

variable {q : ℕ}

/-- The cyclic subgroup computation, expressed in any injectively encoded cyclic group. -/
theorem cyclic_fiber_iff {G : Type*} [AddMonoid G]
    (encode : ZMod q →+ G) (hencode : Function.Injective encode) (d c x y : ZMod q) :
    encode x + encode (d * y) = encode c ↔ x = c - d * y := by
  rw [← map_add, hencode.eq_iff, eq_sub_iff_add_eq]

/-- Integer multiples of a point of order `q` descend to a cyclic register. -/
def cyclicPoint {G : Type*} [AddGroup G] (P : G) (hP : addOrderOf P = q) : ZMod q →+ G :=
  ZMod.lift q ⟨zmultiplesHom G P, by
    simp [← hP]⟩

/-- Since `q` is the order of the point, the cyclic register labels give distinct points. -/
theorem cyclicPoint_injective {G : Type*} [AddGroup G] (P : G) (hP : addOrderOf P = q) :
    Function.Injective (cyclicPoint P hP) := by
  intro x y h
  obtain ⟨u, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨v, rfl⟩ := ZMod.intCast_surjective y
  simp only [cyclicPoint, ZMod.lift_coe, zmultiplesHom_apply] at h
  apply sub_eq_zero.mp
  rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, ← hP,
    addOrderOf_dvd_iff_zsmul_eq_zero, sub_zsmul, h, add_neg_cancel]

variable [NeZero q]

/-- Multiplying the generator by the representative of a register label realizes
the cyclic point map. -/
theorem cyclicPoint_eq_nsmul {G : Type*} [AddGroup G] (P : G) (hP : addOrderOf P = q)
    (x : ZMod q) : cyclicPoint P hP x = x.val • P := by
  have hx : ((x.val : ℤ) : ZMod q) = x := by simp
  calc
    cyclicPoint P hP x = cyclicPoint P hP ((x.val : ℤ) : ZMod q) := congrArg _ hx.symm
    _ = x.val • P := by rw [cyclicPoint, ZMod.lift_coe, zmultiplesHom_apply, natCast_zsmul]

/-- For an affine Weierstrass curve, the group-register equation in Section 2.2.3
selects exactly the affine fiber in the two input registers. -/
theorem curve_fiber_iff {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve.Affine F) (P Q : W.Point) (hP : addOrderOf P = q)
    (d c x y : ZMod q) (hQ : Q = d.val • P) :
    x.val • P + y.val • Q = c.val • P ↔ x = c - d * y := by
  have hmul : cyclicPoint P hP (d * y) = y.val • cyclicPoint P hP d := by
    conv_lhs => rw [mul_comm d y, ← ZMod.natCast_zmod_val y, ← nsmul_eq_mul]
    rw [map_nsmul]
  simpa only [hmul, cyclicPoint_eq_nsmul, hQ] using
    cyclic_fiber_iff (cyclicPoint P hP) (cyclicPoint_injective P hP) d c x y

/-- The positive Fourier character of the order-`q` register. -/
noncomputable def phase (t : ZMod q) : ℂ := ZMod.stdAddChar t

/-- Adding exponents multiplies their characters. -/
private theorem phase_add (u v : ZMod q) : phase (u + v) = phase u * phase v := by
  unfold phase
  rw [AddChar.map_add_eq_mul]

/-- Orthogonality of the characters of the cyclic register. -/
private theorem sum_phase (t : ZMod q) :
    (∑ j, phase (t * j)) = if t = 0 then (q : ℂ) else 0 := by
  split_ifs with h
  · simp [phase, h, ZMod.card, nsmul_eq_mul]
  · have h' := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)
    exact h'

/-- The two-register Fourier amplitude of the normalized affine fiber
`x + d * y = c`, evaluated at frequency pair `(a,b)`. -/
noncomputable def fiberFourierAmplitude (d c a b : ZMod q) : ℂ :=
  (∑ y, phase ((c - d * y) * a) * phase (y * b)) /
    ((q : ℂ) * (Real.sqrt (q : ℝ) : ℂ))

/-- The affine-fiber Fourier amplitude vanishes off the dual line. -/
theorem fiberFourierAmplitude_eq (d c a b : ZMod q) :
    fiberFourierAmplitude d c a b =
      if b = d * a then phase (c * a) / (Real.sqrt (q : ℝ) : ℂ) else 0 := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  unfold fiberFourierAmplitude
  have hterm (y : ZMod q) :
      phase ((c - d * y) * a) * phase (y * b) =
        phase (c * a) * phase ((b - d * a) * y) := by
    rw [← phase_add, ← phase_add]
    congr 1
    ring
  simp_rw [hterm]
  rw [← mul_sum, sum_phase]
  simp only [sub_eq_zero]
  by_cases h : b = d * a
  · simp only [h, ite_true]
    rw [mul_comm (phase (c * a))]
    exact mul_div_mul_left _ _ hq
  · simp [h]

/-- Born weight of the pair of measured frequencies in the exact-order model. -/
noncomputable def fiberFourierWeight (d c a b : ZMod q) : ℝ :=
  ‖fiberFourierAmplitude d c a b‖ ^ 2

/-- Every point on the dual line has weight `1/q`, independently of the group-register
measurement, and all other points have weight zero. -/
theorem fiberFourierWeight_eq (d c a b : ZMod q) :
    fiberFourierWeight d c a b = if b = d * a then 1 / (q : ℝ) else 0 := by
  unfold fiberFourierWeight
  rw [fiberFourierAmplitude_eq]
  split_ifs
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    change (‖(ZMod.toCircle (c * a) : ℂ)‖ / _) ^ 2 = _
    rw [Circle.norm_coe, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    simp
  · simp

/-- The exact-order frequency law has total mass one for every affine fiber. -/
theorem sum_fiberFourierWeight (d c : ZMod q) :
    (∑ a, ∑ b, fiberFourierWeight d c a b) = 1 := by
  simp only [fiberFourierWeight_eq, sum_ite_eq', mem_univ, ite_true, sum_const,
    card_univ, ZMod.card, nsmul_eq_mul]
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  field_simp

variable [Fact q.Prime]

/-- Decode a prime-order frequency pair, rejecting the zero divisor frequency. -/
def decodeFrequency (a b : ZMod q) : Option (ZMod q) :=
  if a = 0 then none else some (b / a)

omit [NeZero q] in
/-- On the dual line, the decoder returns the discrete logarithm at every nonzero frequency. -/
theorem decodeFrequency_eq_of_line (d a : ZMod q) (ha : a ≠ 0) :
    decodeFrequency a (d * a) = some d := by
  simp [decodeFrequency, ha]

/-- A single exact-order Fourier readout recovers the discrete logarithm with probability
`1 - 1/q`, for each group-register outcome. The decoder's zero-frequency rejection is
included in this probability. -/
theorem exact_order_dlog_success (d c : ZMod q) :
    (∑ a, ∑ b, if decodeFrequency a b = some d then fiberFourierWeight d c a b else 0) =
      1 - 1 / (q : ℝ) := by
  classical
  have hpoint (a b : ZMod q) :
      (if decodeFrequency a b = some d then fiberFourierWeight d c a b else 0) =
        if b = d * a then (if a = 0 then 0 else 1 / (q : ℝ)) else 0 := by
    rw [fiberFourierWeight_eq]
    by_cases hb : b = d * a
    · subst b
      by_cases ha : a = 0
      · simp [decodeFrequency, ha]
      · simp [decodeFrequency_eq_of_line d a ha, ha]
    · simp [hb]
  simp_rw [hpoint, sum_ite_eq', mem_univ, ite_true]
  have hcond (a : ZMod q) :
      (if a = 0 then 0 else 1 / (q : ℝ)) = 1 / (q : ℝ) -
        (if a = 0 then 1 / (q : ℝ) else 0) := by split_ifs <;> simp
  simp_rw [hcond]
  rw [sum_sub_distrib]
  simp only [sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  field_simp

/-- After observing the group-register point `c.val • P`, apply the two exact
Fourier transforms to the projected and normalized curve-register state. -/
noncomputable def curveFourierAmplitude {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve.Affine F) (P Q : W.Point) (c a b : ZMod q) : ℂ :=
  (∑ y : ZMod q, ∑ x : ZMod q, if x.val • P + y.val • Q = c.val • P then
    phase (x * a) * phase (y * b) else 0) / ((q : ℂ) * (Real.sqrt (q : ℝ) : ℂ))

/-- The group-register projection on the actual curve yields the affine-fiber
Fourier amplitude. -/
theorem curveFourierAmplitude_eq {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve.Affine F) (P Q : W.Point) (hP : addOrderOf P = q)
    (d c a b : ZMod q) (hQ : Q = d.val • P) :
    curveFourierAmplitude W P Q c a b = fiberFourierAmplitude d c a b := by
  simp only [curveFourierAmplitude, fiberFourierAmplitude, curve_fiber_iff W P Q hP _ _ _ _ hQ,
    sum_ite_eq', mem_univ, ite_true]

/-- Exact-order Fourier readout on an affine Weierstrass curve recovers the discrete
logarithm with probability `1 - 1/q` at each group-register outcome. -/
theorem exact_order_curve_dlog_success {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve.Affine F) (P Q : W.Point) (hP : addOrderOf P = q)
    (d c : ZMod q) (hQ : Q = d.val • P) :
    (∑ a, ∑ b, if decodeFrequency a b = some d then
      ‖curveFourierAmplitude W P Q c a b‖ ^ 2 else 0) = 1 - 1 / (q : ℝ) := by
  simpa only [curveFourierAmplitude_eq W P Q hP _ _ _ _ hQ, fiberFourierWeight] using
    exact_order_dlog_success d c

end Qatlib.Papers.ShorElliptic03.MainResults
