/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AffineHSP02.MainResults.TwoQuadrature
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Data.ZMod.Coprime
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.FiniteLaws.FiniteInformationDivergence

@[expose] public section

/-!
# Quantitative separation of affine Fourier readouts

The cosine measurement of [MooreEtAl2002], Theorem 3, is invariant
under sign. A fair choice between the two quadratures recovers the
claimed conditional total-variation scale over the nonzero frequencies.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open Qatlib.Papers.AffineHSP02.MainResults

namespace Qatlib.Papers.AffineHSP02.MainResults

/-- The cosine-only readout cannot distinguish the two opposite parameters.
The weights remain identical even when conditioned on the frequency. -/
theorem cosine_readout_sign_collision (p : ℕ) (m b : ℤ) :
    (fun s : Bool => measProb p m b (true, s)) =
      fun s => measProb p m (-b) (true, s) := by
  funext s
  exact (measProb_X_neg_b p m b s).symm

/-- At zero frequency all parameters have the same two-quadrature law. -/
private theorem zero_frequency_tv (p : ℕ) (b c : ℤ) :
    tvDist (measProb p 0 b) (measProb p 0 c) = 0 := by
  simp [tvDist, measProb, xPlus, xMinus, yPlus, yMinus, phase]

/-- The fair choice of quadrature turns the two coordinate gaps into
their sum of absolute values divided by four. -/
theorem quadrature_tv_formula (p : ℕ) (m b c : ℤ) :
    tvDist (measProb p m b) (measProb p m c) =
      (|Real.cos (phase p m b) - Real.cos (phase p m c)| +
        |Real.sin (phase p m b) - Real.sin (phase p m c)|) / 4 := by
  simp only [tvDist, Fintype.sum_prod_type, Fintype.sum_bool, measProb,
    Bool.false_eq_true, ite_false, ite_true, xPlus, xMinus, yPlus, yMinus]
  have pair (u v : ℝ) :
      |(1 + u) / 2 / 2 - (1 + v) / 2 / 2| +
        |(1 - u) / 2 / 2 - (1 - v) / 2 / 2| = |u-v| / 2 := by
    rw [show (1-u)/2/2 - (1-v)/2/2 = -(u-v)/4 by ring,
        show (1+u)/2/2 - (1+v)/2/2 = (u-v)/4 by ring,
        abs_div, abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<4)]
    ring
  rw [pair, pair]
  ring

/-- The squared chord length between two points on the unit circle
is at most eight times the fair-quadrature total variation. -/
private theorem quadrature_tv_pointwise (p : ℕ) (m b c : ℤ) :
    2 - 2 * Real.cos (phase p m (b-c)) ≤ 8 * tvDist (measProb p m b) (measProb p m c) := by
  let x := phase p m b
  let y := phase p m c
  have hsub : phase p m (b-c) = x-y := by
    simp only [phase, x, y, Int.cast_mul, Int.cast_sub]
    ring
  have square_le (a d : ℝ) (ha : |a| ≤ 1) (hd : |d| ≤ 1) :
      (a-d)^2 ≤ 2*|a-d| := by
    have h := (abs_sub a d).trans (add_le_add ha hd)
    nlinarith [mul_nonneg (abs_nonneg (a-d)) (sub_nonneg.mpr h),
      sq_abs (a-d)]
  rw [quadrature_tv_formula, hsub, Real.cos_sub]
  have hcos := square_le (Real.cos x) (Real.cos y) (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
  have hsin := square_le (Real.sin x) (Real.sin y) (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
  change _ ≤ 8 * ((|Real.cos x - Real.cos y| + |Real.sin x - Real.sin y|)/4)
  nlinarith [Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq y]

/-- The frequency average of a nontrivial character's cosine is zero. -/
private theorem phase_cos_sum_zero (p : ℕ) (hp : 1 < p) (d : ℤ)
    (hd : IsCoprime d (p : ℤ)) :
    (∑ m : Fin p, Real.cos (phase p (m.val : ℤ) d)) = 0 := by
  let w := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d / p))
  have hw : IsPrimitiveRoot w p :=
    Complex.isPrimitiveRoot_exp_of_isCoprime d p (by omega) hd
  have hsum : (∑ m : Fin p, w ^ m.val) = 0 := by
    rw [Fin.sum_univ_eq_sum_range]
    exact hw.geom_sum_eq_zero hp
  have hre := congrArg Complex.reAddGroupHom hsum
  rw [map_sum Complex.reAddGroupHom, map_zero] at hre
  convert hre using 1
  apply Finset.sum_congr rfl
  intro m hm
  have harg : ((phase p (m.val : ℤ) d : ℝ) : ℂ) * Complex.I =
      (m.val : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (d / p)) := by
    simp only [phase, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_intCast, Complex.ofReal_natCast, Int.cast_mul, Int.cast_natCast]
    ring
  change _ = (Complex.exp _ ^ m.val).re
  rw [← Complex.exp_nat_mul, ← harg, Complex.exp_ofReal_mul_I_re]

/-- The two-quadrature conditional readout has total variation at least the
source's constant after averaging uniformly over nonzero frequencies.
The coprimality premise holds for every distinct parameter pair modulo a prime. -/
theorem quadrature_nonzero_frequency_separation (p : ℕ) (hp : 1 < p) (b c : ℤ)
    (hbc : IsCoprime (b-c) (p : ℤ)) :
    (p : ℝ) / (4 * (p - 1)) ≤
      (∑ m : Fin p, tvDist (measProb p (m.val : ℤ) b)
        (measProb p (m.val : ℤ) c)) / ((p : ℝ) - 1) := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin p)))
    (fun m _ => quadrature_tv_pointwise p m.val b c)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, phase_cos_sum_zero p hp (b-c) hbc, mul_zero, sub_zero] at h
  calc
    (p : ℝ) / (4 * ((p : ℝ) - 1)) =
        ((p : ℝ) / 4) / ((p : ℝ) - 1) := by rw [div_div]
    _ ≤ _ := (div_le_div_iff_of_pos_right (by linarith : 0 < (p : ℝ) - 1)).2 (by linarith)

open Finset
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence

/-- The four readout weights are nonnegative by the scalar trigonometric bounds. -/
theorem quadrature_prob_nonneg (p : ℕ) (m b : ℤ) (outcome : Bool × Bool) :
    0 ≤ measProb p m b outcome := by
  have hc1 := Real.neg_one_le_cos (phase p m b)
  have hc2 := Real.cos_le_one (phase p m b)
  have hs1 := Real.neg_one_le_sin (phase p m b)
  have hs2 := Real.sin_le_one (phase p m b)
  rcases outcome with ⟨q, s⟩
  cases q <;> cases s <;> simp only [measProb, Bool.false_eq_true, ite_false, ite_true,
    xPlus, xMinus, yPlus, yMinus] <;> linarith

/-- Conditional on the informative representation, record the uniformly
sampled nonzero frequency and the outcomes of a fair two-quadrature readout. -/
noncomputable def conditionalFourierReadout (q : ℕ) (hq : 0 < q) (b : ℤ) :
    FinDist (Fin q × (Bool × Bool)) where
  prob o := measProb (q+1) (o.1.val+1) b o.2 / (q : ℝ)
  nonneg o := div_nonneg (quadrature_prob_nonneg _ _ _ _) (Nat.cast_nonneg q)
  sum_one := by
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [Fintype.sum_prod_type]
    simp_rw [← sum_div, measProb_sum]
    simp [hqR]

/-- The total variation of the conditional record is the frequency-averaged
readout separation, with the uninformative zero term deleted. -/
theorem conditional_fourier_readout_tv (q : ℕ) (hq : 0 < q) (b c : ℤ) :
    tv (conditionalFourierReadout q hq b) (conditionalFourierReadout q hq c) =
      (∑ m : Fin (q+1), tvDist (measProb (q+1) (m.val : ℤ) b)
        (measProb (q+1) (m.val : ℤ) c)) / (q : ℝ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.cast_zero, zero_frequency_tv, zero_add]
  unfold tv
  rw [Fintype.sum_prod_type]
  simp only [conditionalFourierReadout]
  simp_rw [← sub_div, abs_div, abs_of_pos hqR, ← sum_div, tvDist, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  rw [← mul_sum]
  ring

/-- The actual two-quadrature conditional records separate every distinct pair
of prime-field parameters by at least the source's conditional scale. -/
theorem conditional_fourier_readout_separation (q : ℕ) (hq : 0 < q)
    (hp : Nat.Prime (q+1)) (b c : ℤ)
    (hbc : (b : ZMod (q+1)) ≠ (c : ZMod (q+1))) :
    ((q+1 : ℕ) : ℝ) / (4 * (q : ℝ)) ≤
      tv (conditionalFourierReadout q hq b) (conditionalFourierReadout q hq c) := by
  let : Fact (Nat.Prime (q+1)) := ⟨hp⟩
  have hd : IsCoprime (b-c) ((q+1 : ℕ) : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra h
    have hn := (ZMod.eq_zero_iff_gcd_ne_one (a := b-c) (p := q+1)).mpr h
    exact hbc (sub_eq_zero.mp (by simpa only [Int.cast_sub] using hn))
  rw [conditional_fourier_readout_tv]
  simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
    quadrature_nonzero_frequency_separation (q+1) (by omega) b c hd


/-- Include one common uninformative outcome of probability `1/p`, and the
stable frequency-and-quadrature record otherwise. The support performs the
same conditioning as the source's representation-name selection. -/
noncomputable def fullFourierReadout (q : ℕ) (hq : 0 < q) (b : ℤ) :
    FinDist (Option (Fin q × (Bool × Bool))) where
  prob
    | none => 1 / ((q : ℝ) + 1)
    | some o => (q : ℝ) / ((q : ℝ) + 1) * (conditionalFourierReadout q hq b).prob o
  nonneg o := by
    cases o with
    | none => positivity
    | some o =>
      exact mul_nonneg (by positivity) ((conditionalFourierReadout q hq b).nonneg o)
  sum_one := by
    rw [Fintype.sum_option, ← mul_sum, FinDist.sum_one, mul_one, ← add_div]
    rw [add_comm, div_self (by positivity : (q : ℝ) + 1 ≠ 0)]

/-- Adding the uninformative outcomes to the repaired readout leaves
a total-variation gap of at least one quarter per trial. -/
theorem full_fourier_readout_separation (q : ℕ) (hq : 0 < q) (hp : Nat.Prime (q+1))
    (b c : ℤ) (hbc : (b : ZMod (q+1)) ≠ (c : ZMod (q+1))) :
    (1/4 : ℝ) ≤ tv (fullFourierReadout q hq b) (fullFourierReadout q hq c) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have ha : 0 ≤ (q : ℝ) / ((q : ℝ) + 1) := by positivity
  have hcond := conditional_fourier_readout_separation q hq hp b c hbc
  have heq :
      tv (fullFourierReadout q hq b) (fullFourierReadout q hq c) =
        (q : ℝ) / ((q : ℝ) + 1) *
          tv (conditionalFourierReadout q hq b) (conditionalFourierReadout q hq c) := by
    unfold tv
    rw [Fintype.sum_option]
    simp only [fullFourierReadout, sub_self, abs_zero, zero_add]
    simp_rw [← mul_sub, abs_mul, abs_of_nonneg ha]
    rw [← mul_sum]
    ring
  calc
    _ = (q : ℝ) / ((q : ℝ) + 1) * (((q+1 : ℕ) : ℝ) / (4 * (q : ℝ))) := by
      push_cast
      field_simp
    _ ≤ _ := heq ▸ mul_le_mul_of_nonneg_left hcond ha

/-- Residues in the canonical interval remain distinct after passing to
the prime residue field. -/
theorem canonical_parameters_distinct {p : ℕ} (b c : Fin p) (h : b ≠ c) :
    ((b.val : ℤ) : ZMod p) ≠ ((c.val : ℤ) : ZMod p) := by
  have hp : p ≠ 0 := by omega
  let : NeZero p := ⟨hp⟩
  intro hz
  apply h
  apply Fin.ext
  have hv := congrArg ZMod.val hz
  simpa only [Int.cast_natCast, ZMod.val_natCast_of_lt b.isLt, ZMod.val_natCast_of_lt c.isLt] using hv

end Qatlib.Papers.AffineHSP02.MainResults
