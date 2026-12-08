/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Photon number moments of coherent cat states

The normalizing overlap and Mandel statistic in
[the fixed cat-state article](https://arxiv.org/pdf/2308.03002v1#page=3)
are evaluated in the Fock number basis. The displayed odd-state expression on
PDF page 3 is positive for nonzero amplitudes. The normalized odd number
distribution instead yields a negative Mandel statistic.
-/

namespace Qatlib.Papers.Su11CatStats23.MainResults

open scoped BigOperators Nat

set_option autoImplicit false
set_option warningAsError true

/-- The relative coefficient is +1 for the even cat and −1 for the odd cat. -/
def catSign (odd : Bool) : ℝ :=
  if odd then -1 else 1

/-- The absolute coherent overlap as a function of the mean seed occupation. -/
noncomputable def catOverlap (x : ℝ) : ℝ :=
  Real.exp (-2 * x)

/-- The exponential series denominator for the selected number parity. -/
noncomputable def catPartition (x : ℝ) (odd : Bool) : ℝ :=
  Real.exp x + catSign odd * Real.exp (-x)

/-- The real number-series term before the exponential normalization. -/
noncomputable def numberTerm (x : ℝ) (n : ℕ) : ℝ :=
  x ^ n / (n ! : ℝ)

/-- The normalized cat number law, written as the selected parity of the exponential series. -/
noncomputable def catPhotonWeight (x : ℝ) (odd : Bool) (n : ℕ) : ℝ :=
  (numberTerm x n + catSign odd * numberTerm (-x) n) / catPartition x odd

/-- The number-basis amplitude of the real coherent-state superposition. -/
noncomputable def catAmplitude (a : ℝ) (odd : Bool) (n : ℕ) : ℝ :=
  (a ^ n + catSign odd * (-a) ^ n) /
    Real.sqrt (2 * catPartition (a ^ 2) odd * (n ! : ℝ))

/-- The normalization in Eq. (9) is defined for a seed of positive mean occupation. -/
theorem cat_overlap_between_zero_one {x : ℝ} (hx : 0 < x) :
    0 < catOverlap x ∧ catOverlap x < 1 := by
  refine ⟨Real.exp_pos _, ?_⟩
  unfold catOverlap
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (by linarith)

/-- The exponential partition is positive for both parity choices. -/
theorem cat_partition_pos {x : ℝ} (hx : 0 < x) (odd : Bool) :
    0 < catPartition x odd := by
  cases odd
  · simp [catPartition, catSign]
    positivity
  · have h : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
    simpa [catPartition, catSign, sub_eq_add_neg] using sub_pos.mpr h

/-- The positive partition is the coherent intensity times the overlap normalization. -/
theorem cat_partition_overlap (x : ℝ) (odd : Bool) :
    catPartition x odd = Real.exp x * (1 + catSign odd * catOverlap x) := by
  have h : Real.exp x * catOverlap x = Real.exp (-x) := by
    unfold catOverlap
    rw [← Real.exp_add, show x + -2 * x = -x by ring]
  rw [catPartition, mul_add, mul_one, mul_left_comm (Real.exp x) (catSign odd), h]

/-- Negating the coherent amplitude multiplies the number term by the number parity. -/
private theorem neg_pow_parity (x : ℝ) (n : ℕ) :
    (-x) ^ n = (-1 : ℝ) ^ n * x ^ n := by
  rw [← mul_pow, neg_one_mul]

/-- The selected normalization converts the squared Fock amplitude to a photon probability. -/
theorem cat_amplitude_sq {a : ℝ} (ha : a ≠ 0) (odd : Bool) (n : ℕ) :
    catAmplitude a odd n ^ 2 = catPhotonWeight (a ^ 2) odd n := by
  have hz := cat_partition_pos (sq_pos_of_ne_zero ha) odd
  have hf : 0 < (n ! : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hs : 0 ≤ 2 * catPartition (a ^ 2) odd * (n ! : ℝ) := by positivity
  have hsq : (a ^ n) ^ 2 = (a ^ 2) ^ n := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  rw [catAmplitude, div_pow, Real.sq_sqrt hs, catPhotonWeight, numberTerm, numberTerm,
    neg_pow_parity a, neg_pow_parity (a ^ 2)]
  rcases neg_one_pow_eq_or ℝ n with hn | hn <;> cases odd <;>
    simp [catSign, hn] <;> field_simp [hz.ne', hf.ne'] <;> nlinarith

/-- The selected even or odd number contribution is nonnegative. -/
theorem cat_photon_weight_nonneg {x : ℝ} (hx : 0 < x) (odd : Bool) (n : ℕ) :
    0 ≤ catPhotonWeight x odd n := by
  have hm := cat_amplitude_sq (Real.sqrt_pos.2 hx).ne' odd n
  rw [Real.sq_sqrt hx.le] at hm
  rw [← hm]
  exact sq_nonneg _

/-- The exponential series sums to the real exponential for either signed argument. -/
private theorem number_term_hasSum (x : ℝ) :
    HasSum (numberTerm x) (Real.exp x) := by
  change HasSum (fun n : ℕ => x ^ n / (n ! : ℝ)) (Real.exp x)
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

/-- Shifting one factorial index extracts the occupation factor in the first moment. -/
private theorem number_term_succ (x : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * numberTerm x (n + 1) = x * numberTerm x n := by
  have h : 0 < (n ! : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hn : 0 < (n : ℝ) + 1 := by positivity
  simp only [numberTerm, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp [h.ne', hn.ne']

/-- The signed series of number-weighted exponential terms has the first moment. -/
private theorem number_first_hasSum (x : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) * numberTerm x n) (x * Real.exp x) := by
  let f : ℕ → ℝ := fun n => (n : ℝ) * numberTerm x n
  have h : HasSum (fun n : ℕ => f (n + 1)) (x * Real.exp x) :=
    HasSum.congr_fun ((number_term_hasSum x).mul_left x) (number_term_succ x)
  have hs := (hasSum_nat_add_iff (f := f) 1).mp h
  simpa [f] using hs

/-- The signed second factorial moment follows by shifting the number series twice. -/
private theorem number_factorial_two_hasSum (x : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * numberTerm x n)
      (x ^ 2 * Real.exp x) := by
  have hterm (n : ℕ) :
      ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * numberTerm x (n + 2) =
        x ^ 2 * numberTerm x n := by
    calc
      _ = ((n + 1 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) * numberTerm x (n + 2)) := by
        push_cast
        ring
      _ = x * (((n + 1 : ℕ) : ℝ) * numberTerm x (n + 1)) := by
        rw [show n + 2 = (n + 1) + 1 from rfl, number_term_succ]
        ring
      _ = _ := by rw [number_term_succ, ← mul_assoc, pow_two]
  let f : ℕ → ℝ := fun n => (n : ℝ) * ((n : ℝ) - 1) * numberTerm x n
  have h : HasSum (fun n : ℕ => f (n + 2)) (x ^ 2 * Real.exp x) :=
    HasSum.congr_fun ((number_term_hasSum x).mul_left (x ^ 2)) hterm
  have hs := (hasSum_nat_add_iff (f := f) 2).mp h
  simpa [f, Finset.sum_range_succ] using hs

/-- The physical photon-number law sums to one for either selection. -/
theorem cat_photon_weight_hasSum {x : ℝ} (hx : 0 < x) (odd : Bool) :
    HasSum (catPhotonWeight x odd) 1 := by
  have hz := cat_partition_pos hx odd
  have h := HasSum.div_const ((number_term_hasSum x).add
    ((number_term_hasSum (-x)).mul_left (catSign odd))) (catPartition x odd)
  change HasSum (catPhotonWeight x odd) (catPartition x odd / catPartition x odd) at h
  rwa [div_self hz.ne'] at h

/-- The squared real Fock amplitudes of the selected coherent cat sum to one. -/
theorem cat_amplitude_hasSum {a : ℝ} (ha : a ≠ 0) (odd : Bool) :
    HasSum (fun n => catAmplitude a odd n ^ 2) 1 := by
  simpa only [cat_amplitude_sq ha] using cat_photon_weight_hasSum (sq_pos_of_ne_zero ha) odd

/-- The measured mean occupation in terms of the coherent overlap. -/
noncomputable def sourceMean (x : ℝ) (odd : Bool) : ℝ :=
  x * (1 - catSign odd * catOverlap x) / (1 + catSign odd * catOverlap x)

/-- The measured first moment of the actual number law gives the source mean. -/
theorem cat_photon_first_hasSum {x : ℝ} (hx : 0 < x) (odd : Bool) :
    HasSum (fun n : ℕ => (n : ℝ) * catPhotonWeight x odd n) (sourceMean x odd) := by
  have h := HasSum.div_const ((number_first_hasSum x).add
    ((number_first_hasSum (-x)).mul_left (catSign odd))) (catPartition x odd)
  have hin : (fun n : ℕ => (n : ℝ) * catPhotonWeight x odd n) =
      fun n : ℕ => ((n : ℝ) * numberTerm x n +
        catSign odd * ((n : ℝ) * numberTerm (-x) n)) / catPartition x odd := by
    funext n
    unfold catPhotonWeight
    ring
  rw [hin]
  have hs : Real.exp (-x) = Real.exp x * catOverlap x := by
    rw [catOverlap, ← Real.exp_add, show x + -2 * x = -x by ring]
  have hqual : 1 + catSign odd * catOverlap x ≠ 0 := by
    obtain ⟨hspos,hsl⟩ := cat_overlap_between_zero_one hx
    cases odd <;> simp [catSign] <;> linarith
  have hout : (x * Real.exp x + catSign odd * (-x * Real.exp (-x))) / catPartition x odd =
      sourceMean x odd := by
    rw [sourceMean, cat_partition_overlap, hs]
    field_simp [hqual, (Real.exp_pos x).ne']
    ring
  rwa [hout] at h

/-- Moving the occupation index by two leaves the selected parity identical. -/
theorem cat_photon_factorial_two_hasSum {x : ℝ} (hx : 0 < x) (odd : Bool) :
    HasSum (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * catPhotonWeight x odd n) (x ^ 2) := by
  have h := HasSum.div_const ((number_factorial_two_hasSum x).add
    ((number_factorial_two_hasSum (-x)).mul_left (catSign odd))) (catPartition x odd)
  have heq : (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * catPhotonWeight x odd n) =
      fun n : ℕ => ((n : ℝ) * ((n : ℝ) - 1) * numberTerm x n +
        catSign odd * ((n : ℝ) * ((n : ℝ) - 1) * numberTerm (-x) n)) / catPartition x odd := by
    funext n
    unfold catPhotonWeight
    ring
  rw [heq]
  have hfactor : x ^ 2 * Real.exp x + catSign odd * ((-x) ^ 2 * Real.exp (-x)) =
      x ^ 2 * catPartition x odd := by
    unfold catPartition
    ring
  rwa [hfactor, mul_div_cancel_right₀ _ (cat_partition_pos hx odd).ne'] at h

/-- The second ordinary moment is the sum of the factorial and first moments. -/
theorem cat_photon_second_hasSum {x : ℝ} (hx : 0 < x) (odd : Bool) :
    HasSum (fun n : ℕ => (n : ℝ) ^ 2 * catPhotonWeight x odd n) (x ^ 2 + sourceMean x odd) := by
  convert (cat_photon_factorial_two_hasSum hx odd).add (cat_photon_first_hasSum hx odd) using 1
  funext n
  ring

/-- The Mandel Q statistic of Eq. (6) uses both actual photon-number moments. -/
noncomputable def mandelQ (x : ℝ) (odd : Bool) : ℝ :=
  let mean := ∑' n : ℕ, (n : ℝ) * catPhotonWeight x odd n
  let second := ∑' n : ℕ, (n : ℝ) ^ 2 * catPhotonWeight x odd n
  (second - mean ^ 2) / mean - 1

/-- The true normalized cat number law gives the corrected Mandel statistic. -/
theorem mandel_q_eq {x : ℝ} (hx : 0 < x) (odd : Bool) :
    mandelQ x odd = catSign odd * (4 * x * catOverlap x / (1 - catOverlap x ^ 2)) := by
  obtain ⟨hs, hslt⟩ := cat_overlap_between_zero_one hx
  have hsub : 1 - catOverlap x ≠ 0 := by linarith
  have hadd : 1 + catOverlap x ≠ 0 := by linarith
  have hsq : 1 - catOverlap x ^ 2 ≠ 0 := by
    nlinarith [mul_pos (show 0 < 1 - catOverlap x by linarith) (show 0 < 1 + catOverlap x by linarith)]
  have reduce (m : ℝ) (hm : m ≠ 0) :
      (x ^ 2 + m - m ^ 2) / m - 1 = x ^ 2 / m - m := by
    field_simp [hm]
    ring
  have swap (a b : ℝ) (ha : a ≠ 0) :
      x ^ 2 / (x * a / b) = x * b / a := by
    rw [div_div_eq_mul_div]
    field_simp [ha, hx.ne']
  unfold mandelQ
  simp only [(cat_photon_first_hasSum hx odd).tsum_eq, (cat_photon_second_hasSum hx odd).tsum_eq]
  cases odd
  · have hm : sourceMean x false = x * (1 - catOverlap x) / (1 + catOverlap x) := by
      simp [sourceMean, catSign]
    rw [hm, reduce _ (div_ne_zero (mul_ne_zero hx.ne' hsub) hadd), swap _ _ hsub]
    simp [catSign]
    field_simp [hsub, hadd, hsq]
    ring
  · have hm : sourceMean x true = x * (1 + catOverlap x) / (1 - catOverlap x) := by
      simp [sourceMean, catSign, sub_eq_add_neg]
    rw [hm, reduce _ (div_ne_zero (mul_ne_zero hx.ne' hadd) hsub), swap _ _ hadd]
    simp [catSign]
    field_simp [hsub, hadd, hsq]
    ring

/-- The actual odd cat is sub-Poissonian for every nonzero coherent amplitude. -/
theorem odd_mandel_q_neg {x : ℝ} (hx : 0 < x) : mandelQ x true < 0 := by
  obtain ⟨hs, hslt⟩ := cat_overlap_between_zero_one hx
  have h : 0 < 1 - catOverlap x ^ 2 := by
    nlinarith [mul_pos (show 0 < 1 - catOverlap x by linarith) (show 0 < 1 + catOverlap x by linarith)]
  rw [mandel_q_eq hx]
  simp [catSign]
  positivity

/-- The expression printed for both even and odd inputs on PDF page 3. -/
noncomputable def printedMandel (x : ℝ) : ℝ :=
  4 * x * Real.exp (-x) / (1 + Real.exp (-4 * x))

/-- The printed expression is strictly positive, including when labeled odd. -/
theorem printed_mandel_pos {x : ℝ} (hx : 0 < x) : 0 < printedMandel x := by
  unfold printedMandel
  positivity

/-- The printed strict negative inequality fails at every positive seed occupation. -/
theorem printed_odd_inequality_false {x : ℝ} (hx : 0 < x) : ¬ printedMandel x < 0 :=
  not_lt_of_ge (printed_mandel_pos hx).le

/-- The printed odd expression cannot equal the measured odd statistic. -/
theorem printed_odd_mandel_ne {x : ℝ} (hx : 0 < x) : printedMandel x ≠ mandelQ x true :=
  ne_of_gt ((odd_mandel_q_neg hx).trans (printed_mandel_pos hx))

end Qatlib.Papers.Su11CatStats23.MainResults
