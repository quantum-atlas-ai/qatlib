/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.EightIntervalDecoder
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseIntegerQuarter
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseSampleCountBits

@[expose] public section

/-!
# Eight-interval localization from integer Hadamard counts

[Kitaev1995], Lemma 10. Sign tests and quarter-turns reduce the empirical
integer vector to the nonnegative quadrant. Integer square comparisons
then supply an octant with the precision required for localization.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Concepts.HspRecovery.KitaevReadout

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Converts a local quadrant label to an octant after a specified
number of quarter-turns. -/
def phaseShiftQuarterOctant (q : ℕ) (j : Fin 3) : Fin 8 :=
  ⟨(2*q+j.val)%8, Nat.mod_lt _ (by decide)⟩

/-- Computes one of eight phase intervals from signed integer coordinates.
Quarter-turns act by coordinate swaps and sign changes. -/
def phaseIntegerOctant (x y : ℤ) : Fin 8 :=
  if 0 ≤ x then
    if 0 ≤ y then phaseShiftQuarterOctant 0 (phaseQuarterOctant x y)
    else phaseShiftQuarterOctant 3 (phaseQuarterOctant (-y) x)
  else
    if 0 ≤ y then phaseShiftQuarterOctant 1 (phaseQuarterOctant y (-x))
    else phaseShiftQuarterOctant 2 (phaseQuarterOctant (-x) (-y))

/-- Turning both the sample direction and its selected label preserves the
half-octant error after normalization modulo one. -/
private theorem phase_shift_octant_close (q : ℕ) (j : Fin 3) (θ α : ℝ) (u : ℤ)
    (hθ : θ = α+(q : ℝ)*Real.pi/2+(u : ℝ)*(2*Real.pi))
    (h : |(j.val : ℝ)*Real.pi/4-α| ≤ Real.pi/8) :
    WrappedPhaseWithin (1/16) (octantCenter (phaseShiftQuarterOctant q j) : ℝ) (θ/(2*Real.pi)) := by
  let k := (2*q+j.val)/8
  let o := phaseShiftQuarterOctant q j
  have hπ : 0 < Real.pi := Real.pi_pos
  have hpos : 0 < 2*Real.pi := by positivity
  have hc : (o.val : ℝ)+8*(k : ℝ) = 2*(q : ℝ)+(j.val : ℝ) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.mod_add_div (2*q+j.val) 8)
    push_cast at h
    exact h
  have ho : (octantCenter o : ℝ) = (j.val : ℝ)/8+(q : ℝ)/4-(k : ℝ) := by
    change (((o.val : ℚ)/8 : ℚ) : ℝ) = _
    push_cast
    linarith only [hc]
  have hphase : θ/(2*Real.pi) = α/(2*Real.pi)+(q : ℝ)/4+(u : ℝ) := by
    rw [hθ]
    field_simp
    ring
  have hnormalized : (j.val : ℝ)/8-α/(2*Real.pi) = ((j.val : ℝ)*Real.pi/4-α)/(2*Real.pi) := by
    field_simp
    ring
  refine ⟨(k : ℤ)+u, ?_⟩
  change |(octantCenter o : ℝ)-θ/(2*Real.pi)+((k : ℤ)+u : ℤ)| ≤ _
  rw [ho, hphase]
  push_cast
  rw [show (j.val : ℝ)/8+(q : ℝ)/4-(k : ℝ) - (α/(2*Real.pi)+(q : ℝ)/4+(u : ℝ)) +
      ((k : ℝ)+(u : ℝ)) = (j.val : ℝ)/8-α/(2*Real.pi) by ring,
      hnormalized, abs_div, abs_of_pos hpos]
  apply (div_le_iff₀ hpos).mpr
  linarith only [h]

/-- The integer octant represents the true direction of the integer
vector to within half an octant, including the zero vector. -/
theorem phase_integer_octant_close (x y : ℤ) :
    WrappedPhaseWithin (1/16) (octantCenter (phaseIntegerOctant x y) : ℝ)
      (Complex.arg ⟨(x : ℝ), (y : ℝ)⟩/(2*Real.pi)) := by
  let z : ℂ := ⟨(x : ℝ), (y : ℝ)⟩
  have hπ : 0 < Real.pi := Real.pi_pos
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · simp only [phaseIntegerOctant, hx, hy, ite_true]
      exact phase_shift_octant_close 0 _ z.arg z.arg 0 (by push_cast; ring)
        (phase_quarter_octant_close x y hx hy)
    · simp only [phaseIntegerOctant, hx, hy, ite_true, ite_false]
      let w : ℂ := ⟨((-y : ℤ) : ℝ), (x : ℝ)⟩
      have hy' : 0 < -y := neg_pos.mpr (lt_of_not_ge hy)
      have hw : w ≠ 0 := by
        intro he
        have hh := congrArg Complex.re he
        change ((-y : ℤ) : ℝ) = 0 at hh
        have he' : (-y : ℤ) = 0 := by exact_mod_cast hh
        omega
      have hb := phase_quarter_arg_bounds (-y) x hy'.le hx
      change 0 ≤ w.arg ∧ w.arg ≤ Real.pi/2 at hb
      have hz : z = (-Complex.I)*w := by
        apply Complex.ext <;> simp [z, w, Complex.mul_re, Complex.mul_im]
      have harg : z.arg = w.arg+3*Real.pi/2+(((-1 : ℤ) : ℝ))*(2*Real.pi) := by
        rw [hz, Complex.arg_mul (neg_ne_zero.mpr Complex.I_ne_zero) hw (by
          rw [Complex.arg_neg_I]
          exact ⟨by linarith only [hπ, hb.1], by linarith only [hπ, hb.2]⟩), Complex.arg_neg_I]
        push_cast
        ring
      apply phase_shift_octant_close 3 _ z.arg w.arg (-1) (by simpa only [Nat.cast_ofNat] using harg)
      exact phase_quarter_octant_close (-y) x hy'.le hx
  · by_cases hy : 0 ≤ y
    · simp only [phaseIntegerOctant, hx, hy, ite_true, ite_false]
      let w : ℂ := ⟨(y : ℝ), ((-x : ℤ) : ℝ)⟩
      have hx' : 0 < -x := neg_pos.mpr (lt_of_not_ge hx)
      have hw : w ≠ 0 := by
        intro he
        have hh := congrArg Complex.im he
        change ((-x : ℤ) : ℝ) = 0 at hh
        have he' : (-x : ℤ) = 0 := by exact_mod_cast hh
        omega
      have hb := phase_quarter_arg_bounds y (-x) hy hx'.le
      change 0 ≤ w.arg ∧ w.arg ≤ Real.pi/2 at hb
      have hz : z = Complex.I*w := by
        apply Complex.ext <;> simp [z, w, Complex.mul_re, Complex.mul_im]
      have harg : z.arg = w.arg+(1 : ℝ)*Real.pi/2+(0 : ℝ)*(2*Real.pi) := by
        rw [hz, Complex.arg_mul Complex.I_ne_zero hw (by
          rw [Complex.arg_I]
          exact ⟨by linarith only [hπ, hb.1], by linarith only [hb.2]⟩), Complex.arg_I]
        ring
      apply phase_shift_octant_close 1 _ z.arg w.arg 0 (by simpa only [Nat.cast_one, Int.cast_zero] using harg)
      exact phase_quarter_octant_close y (-x) hy hx'.le
    · simp only [phaseIntegerOctant, hx, hy, ite_false]
      let w : ℂ := ⟨((-x : ℤ) : ℝ), ((-y : ℤ) : ℝ)⟩
      have hx' : 0 < -x := neg_pos.mpr (lt_of_not_ge hx)
      have hy' : 0 < -y := neg_pos.mpr (lt_of_not_ge hy)
      have hw : 0 < w.im := by
        change 0 < ((-y : ℤ) : ℝ)
        exact_mod_cast hy'
      have hz : z = -w := by apply Complex.ext <;> simp [z, w]
      have harg : z.arg = w.arg+(2 : ℝ)*Real.pi/2+(((-1 : ℤ) : ℝ))*(2*Real.pi) := by
        rw [hz, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw]
        push_cast
        ring
      apply phase_shift_octant_close 2 _ z.arg w.arg (-1) (by simpa only [Nat.cast_ofNat] using harg)
      exact phase_quarter_octant_close (-x) (-y) hx'.le hy'.le

/-- The octant selector on the cosine and sine sample counts, with no
real arithmetic in the selector. -/
def phaseSampleOctant (s : ℕ) (ω : Fin (s+s) → Bool) : Fin 8 :=
  let c := (phaseSampleCountBits s ω).1
  phaseIntegerOctant ((s : ℤ)-2*(binomialBitValue c.1 : ℤ))
    (2*(binomialBitValue c.2 : ℤ)-(s : ℤ))

/-- The bit counters produce the same two integer coordinates as the
source empirical data. -/
theorem phase_sample_octant_coordinates (s : ℕ) (ω : Fin (s+s) → Bool) :
    phaseSampleOctant s ω =
      phaseIntegerOctant (phaseSampleCoordinates s ω).1 (phaseSampleCoordinates s ω).2 := by
  have h := (phase_sample_count_bits_spec s ω).1
  have h₁ : binomialBitValue (phaseSampleCountBits s ω).1.1 = (phaseSampleCounts s ω).1 :=
    congrArg Prod.fst h
  have h₂ : binomialBitValue (phaseSampleCountBits s ω).1.2 = (phaseSampleCounts s ω).2 :=
    congrArg Prod.snd h
  dsimp only [phaseSampleOctant, phaseSampleCoordinates]
  rw [h₁, h₂]

/-- The integer selector supplies a source interval on every record on
which the phase estimator has error at most one sixteenth. -/
theorem phase_sample_integer_octant_localizes (s : ℕ) (ω : Fin (s+s) → Bool)
    (hs : 0 < s) (φ : ℝ) (h : WrappedPhaseWithin (1/16) (eigenphaseDecode s ω) φ) :
    InSourcePhaseInterval (phaseSampleOctant s ω) φ := by
  have hh := phase_integer_octant_close (phaseSampleCoordinates s ω).1 (phaseSampleCoordinates s ω).2
  rw [← phase_sample_integer_argument s ω hs, ← phase_sample_octant_coordinates s ω] at hh
  obtain ⟨m, hm⟩ := hh
  obtain ⟨t, ht⟩ := h
  apply (mem_source_phase_interval_iff _ _).mpr
  refine ⟨m+t, ?_⟩
  let c : ℝ := octantCenter (phaseSampleOctant s ω)
  change |c-eigenphaseDecode s ω+(m : ℝ)| ≤ 1/16 at hm
  change |c-φ+((m+t : ℤ) : ℝ)| ≤ _
  rw [show c-φ+((m+t : ℤ) : ℝ) = (c-eigenphaseDecode s ω+m)+(eigenphaseDecode s ω-φ+t) by
      push_cast; ring]
  exact (abs_add_le _ _).trans (by linarith only [hm, ht])

/-- The dyadic grid estimate obtained from the integer octants of the
whole Hadamard record. -/
def integerMultiscalePhaseDecode (n s : ℕ) (ω : Fin (n+1) → Fin (s+s) → Bool) : ℚ :=
  decodeDyadicOctants n (fun j => phaseSampleOctant s (ω j))

/-- The integer octants give the source dyadic precision on every
record with successful empirical estimators at all scales. -/
theorem integer_multiscale_phase_precision (n s : ℕ) (hs : 0 < s)
    (ω : Fin (n+1) → Fin (s+s) → Bool) (φ : ℝ)
    (hall : ∀ j, WrappedPhaseWithin (1/16) (eigenphaseDecode s (ω j)) ((2 : ℝ)^j.val*φ)) :
    WrappedPhaseWithin ((2 : ℝ)^(-((n+1 : ℕ) : ℤ)-2)) (integerMultiscalePhaseDecode n s ω : ℝ) φ := by
  apply decode_dyadic_octants_source_precision
  intro j
  exact phase_sample_integer_octant_localizes s (ω j) hs _ (hall j)

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
