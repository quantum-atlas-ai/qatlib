/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Qatlib.Concepts.Algebraic.Fourier.FourierRecovery.BoundedFibres
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fourier decoding for bounded-fibre hidden linear forms

[BonehLipton1995], Theorem 1, Lemma 8 and §6.1–6.2
([extended abstract](https://doi.org/10.1007/3-540-44750-4_34)).
The two-variable oracle is `h(x + a y)`. The joint Fourier amplitude is the
sum over inputs with the observed label. The decoding theorems use condition (3)
of §6.1 as a hypothesis on the measured frequencies. The smooth-modulus circuit,
mass of the qualifying outcomes, and total running time require further proofs.
-/

@[expose] public section

namespace Qatlib.Papers.HiddenLinear95.FourierDecoding

open Qatlib.Concepts.FourierRecovery.BoundedFibres

variable {S : Type*} {q W : ℕ}

/-- The bivariate hidden linear oracle with normalized first coefficient. -/
def oracle (h : ℤ → S) (a x y : ℤ) : S :=
  h (x + a * y)

/-- A phase of the order-`W` discrete Fourier transform. -/
noncomputable def phase (W r : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (W : ℂ))

/-- The joint amplitude for the two frequencies and the observed oracle label in §6.1. -/
noncomputable def amplitude [DecidableEq S] (h : ℤ → S) (a : ℤ)
    (s₁ s₂ : Fin W) (b : S) : ℂ :=
  ((q : ℂ) * (W : ℂ))⁻¹ *
    ∑ r : Fin q × Fin q,
      if oracle h a r.1.val r.2.val = b
      then phase W (r.1.val * s₁.val + r.2.val * s₂.val)
      else 0

/-- The Born weight for the measured triple of §6.1. -/
noncomputable def weight [DecidableEq S] (h : ℤ → S) (a : ℤ)
    (s₁ s₂ : Fin W) (b : S) : ℝ :=
  ‖amplitude (q := q) h a s₁ s₂ b‖ ^ 2

/-- The quotient in the division of the first frequency times `q` by `W`. -/
def frequencyQuotient (q : ℕ) (s₁ : Fin W) : ℕ :=
  s₁.val * q / W

/-- The scaled version of observation condition (3) from §6.1. -/
def NearFrequency (q : ℕ) (a : ℤ) (s₁ s₂ : Fin W) : Prop :=
  ∃ t : ℤ, |(s₂.val : ℤ) * q - a * frequencyQuotient q s₁ * W - t * q * W| < q

/-- Round `s₂/W` to the numerator of the closest fraction with denominator `q`.
Ties are rounded up. The qualifying observations admit a unique nearest fraction. -/
def roundedNumerator (q : ℕ) (s₂ : Fin W) : ℤ :=
  (2 * (s₂.val : ℤ) * q + W) / (2 * (W : ℤ))

/-- The rounding rule puts the scaled numerator within half a unit of the input. -/
theorem roundedNumerator_error (q : ℕ) (s₂ : Fin W) :
    2 * |(s₂.val : ℤ) * q - roundedNumerator q s₂ * (W : ℤ)| ≤ W := by
  let x : ℤ := 2 * (s₂.val : ℤ) * q + W
  let w : ℤ := 2 * (W : ℤ)
  have hs := s₂.isLt
  have hw : 0 < w := by dsimp [w]; omega
  have h₁ := Int.emod_nonneg x hw.ne'
  have h₂ := Int.emod_lt_of_pos x hw
  have h₃ := Int.emod_add_mul_ediv x w
  have h₄ : x % w = 2 * ((s₂.val : ℤ) * q -
      roundedNumerator q s₂ * (W : ℤ)) + W := by
    change x % w = 2 * ((s₂.val : ℤ) * q - x / w * (W : ℤ)) + W
    calc
      x % w = x - w * (x / w) := by omega
      _ = _ := by dsimp only [x, w]; ring
  rw [h₄] at h₁ h₂
  dsimp [w] at h₂
  by_cases he : 0 ≤ (s₂.val : ℤ) * q - roundedNumerator q s₂ * (W : ℤ)
  · rw [abs_of_nonneg he]
    omega
  · rw [abs_of_neg (lt_of_not_ge he)]
    omega

/-- A qualifying measured frequency gives `s ≡ a v (mod q)`, as in §6.2. -/
theorem roundedNumerator_modEq {a : ℤ} {s₁ s₂ : Fin W} (hw : 2 * q < W)
    (hnear : NearFrequency q a s₁ s₂) :
    roundedNumerator q s₂ ≡ a * frequencyQuotient q s₁ [ZMOD (q : ℤ)] := by
  obtain ⟨t, ht⟩ := hnear
  let u : ℤ := a * frequencyQuotient q s₁ + t * q
  let s := roundedNumerator q s₂
  have he : |(s₂.val : ℤ) * q - u * W| < q := by
    convert ht using 2
    dsimp only [u]
    ring
  have hround := roundedNumerator_error q s₂
  change 2 * |(s₂.val : ℤ) * q - s * (W : ℤ)| ≤ W at hround
  have hw' : 2 * (q : ℤ) < (W : ℤ) := by exact_mod_cast hw
  have hW : 0 < (W : ℤ) := by omega
  have heq : s = u := by
    have he' := abs_lt.mp he
    rcases lt_trichotomy s u with hlt | heq | hgt
    · have hmul := mul_le_mul_of_nonneg_right (show s + 1 ≤ u by omega) hW.le
      have hlow := le_abs_self ((s₂.val : ℤ) * q - s * (W : ℤ))
      nlinarith only [he'.1, hmul, hlow, hround, hw']
    · exact heq
    · have hmul := mul_le_mul_of_nonneg_right (show u + 1 ≤ s by omega) hW.le
      have hlow := neg_le_abs ((s₂.val : ℤ) * q - s * (W : ℤ))
      nlinarith only [he'.2, hmul, hlow, hround, hw']
  change s ≡ a * frequencyQuotient q s₁ [ZMOD (q : ℤ)]
  rw [heq]
  exact Int.add_mul_modulus_modEq_iff.mpr (Int.ModEq.refl _)

/-- The Fourier congruence determines the coefficient modulo `q / gcd(q,v)`.
The hypothetical candidate solves the same congruence as the hidden coefficient. -/
theorem candidate_modEq_of_frequency {s a candidate : ℤ} {v : ℕ} (hq : 0 < q)
    (ha : s ≡ a * (v : ℤ) [ZMOD (q : ℤ)])
    (hc : s ≡ candidate * (v : ℤ) [ZMOD (q : ℤ)]) :
    a ≡ candidate [ZMOD ((q / q.gcd v : ℕ) : ℤ)] := by
  have h := Int.ModEq.cancel_right_div_gcd (by exact_mod_cast hq) (ha.symm.trans hc)
  simpa [Int.natCast_ediv] using h

/-- A Bézout solution of the measured linear congruence, including nonunit frequencies. -/
def frequencyCandidate (q v : ℕ) (s : ℤ) : ℤ :=
  (s / (q.gcd v : ℤ)) * Nat.gcdA v q

/-- The candidate computed from a qualifying observation is the unique residue
modulo the reduced modulus. For a unit frequency that modulus is `q`. -/
theorem measured_candidate_modEq {a : ℤ} {s₁ s₂ : Fin W} (hq : 0 < q)
    (hw : 2 * q < W) (hnear : NearFrequency q a s₁ s₂) :
    let v := frequencyQuotient q s₁
    a ≡ frequencyCandidate q v (roundedNumerator q s₂) [ZMOD ((q / q.gcd v : ℕ) : ℤ)] := by
  let v := frequencyQuotient q s₁
  let s := roundedNumerator q s₂
  let g := q.gcd v
  have hs : s ≡ a * (v : ℤ) [ZMOD (q : ℤ)] := roundedNumerator_modEq hw hnear
  have hgq : (g : ℤ) ∣ (q : ℤ) := by exact_mod_cast Nat.gcd_dvd_left q v
  have hgv : (g : ℤ) ∣ (v : ℤ) := by exact_mod_cast Nat.gcd_dvd_right q v
  have hgs : (g : ℤ) ∣ s := ((hs.of_dvd hgq).dvd_iff).mpr (dvd_mul_of_dvd_right hgv a)
  have hbez : (v : ℤ) * Nat.gcdA v q ≡ (g : ℤ) [ZMOD (q : ℤ)] := by
    simpa only [g, Nat.gcd_comm q v] using Int.gcd_a_modEq v q
  apply candidate_modEq_of_frequency hq hs
  have hcongr := (hbez.mul_right (s / (g : ℤ))).symm
  rw [Int.mul_ediv_cancel' hgs] at hcongr
  convert hcongr using 1
  unfold frequencyCandidate
  dsimp only [g]
  ring

/-- A nonzero nonunit frequency gives a proper recursive modulus and preserves
the least-prime-divisor promise. -/
theorem nonunit_modulus {v m : ℕ} (hv : 0 < v) (hvq : v < q)
    (hg : 1 < q.gcd v) (hm : m < q.minFac) :
    let d := q.gcd v
    let z := q / d
    z * d = q ∧ 1 < z ∧ d < q ∧ m < d.minFac := by
  let d := q.gcd v
  let z := q / d
  have hd : d ∣ q := Nat.gcd_dvd_left q v
  have hdq : d < q := (Nat.gcd_le_right q hv).trans_lt hvq
  have hzd : z * d = q := Nat.div_mul_cancel hd
  have hz0 : 0 < z := Nat.div_pos hdq.le (by omega)
  have hz : 1 < z := by
    by_contra hle
    have he : z = 1 := by omega
    rw [he, one_mul] at hzd
    omega
  have hp : d.minFac.Prime := Nat.minFac_prime (by omega)
  exact ⟨hzd, hz, hdq, hm.trans_le (Nat.minFac_le_of_dvd hp.two_le
    ((Nat.minFac_dvd d).trans hd))⟩

/-- The restricted oracle test in §6.2 checks the partial answer modulo `z`. -/
theorem partial_candidate_modEq_of_tests {m z d : ℕ} {h : ℤ → S}
    (hq : 0 < q) (hm : m < q.minFac) (hb : Bounded h q m)
    (hz : z * d = q) (hd : d ≠ 0) (a candidate : ℤ)
    (htest : ∀ i : Fin (m + 1),
      oracle h a (-(candidate * (d : ℤ) * i.val)) (d * i.val) = h 0) :
    a ≡ candidate [ZMOD (z : ℤ)] := by
  have ht := coefficient_modEq_of_tests hq hm hb (a * d) (candidate * d) (by
    intro i
    convert htest i using 1
    unfold oracle
    congr 1
    ring)
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd
  apply Int.ModEq.mul_right_cancel' hd'
  simpa [← Int.natCast_mul, hz] using ht

/-- Given a verified coefficient modulo `z`, the smaller oracle is the paper's
`f(z x - candidate y, y)` with coefficient `k` and modulus `d = q / z`.
A correct recursive result for `k` reconstructs the original residue. -/
theorem recursion_step {m z d : ℕ} {h : ℤ → S}
    (hp : ∀ ⦃x y : ℤ⦄, x ≡ y [ZMOD (q : ℤ)] → h x = h y)
    (hb : Bounded h q m) (hz : z * d = q) (hz0 : z ≠ 0)
    {a candidate : ℤ} (ha : a ≡ candidate [ZMOD (z : ℤ)]) :
    ∃ k : ℤ,
      (∀ x y, oracle h a ((z : ℤ) * x - candidate * y) y =
        oracle (fun u => h (z * u)) k x y) ∧
      (∀ ⦃x y : ℤ⦄, x ≡ y [ZMOD (d : ℤ)] → h (z * x) = h (z * y)) ∧
      Bounded (fun x => h (z * x)) d m ∧
      (∀ k', k ≡ k' [ZMOD (d : ℤ)] →
        a ≡ candidate + (z : ℤ) * k' [ZMOD (q : ℤ)]) := by
  obtain ⟨l, hl⟩ := Int.modEq_iff_dvd.mp ha
  have he : a = candidate + (z : ℤ) * (-l) := by linarith only [hl, mul_neg (z : ℤ) l]
  refine ⟨-l, ?_, (fun _ _ h => periodic_restrict hz hp h), bounded_restrict hz hz0 hb, ?_⟩
  · intro x y
    unfold oracle
    congr 1
    rw [he]
    ring
  · intro k' hk
    have hh := (hk.mul_left' (c := (z : ℤ))).add_left candidate
    rw [← Int.natCast_mul, hz] at hh
    simpa only [he] using hh

end Qatlib.Papers.HiddenLinear95.FourierDecoding
