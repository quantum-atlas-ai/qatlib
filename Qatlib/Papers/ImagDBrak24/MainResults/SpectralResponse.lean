/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ImagDBrak24.MainResults.CharacteristicDerivatives
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

@[expose] public section

/-!
# Spectral weights after one DB-QITE step

The characteristic-function update in Eq. (126) of [GluzaEtAl2024ImagDBrak]
multiplies each spectral probability by a real response. The difference of the
responses at two energies has an exact trigonometric factorization. Its slope
estimate is uniform over normalized states, including eigenstates, and depends
only on the spectral width.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults

open Matrix
open Qatlib.Papers.ImagDBrak24
open Qatlib.Foundations.PureStateMath

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The paper's squared-norm condition is the usual normalization condition. -/
theorem isState_iff_normalized (ψ : ι → ℂ) : IsState ψ ↔ Normalized ψ := by
  simp only [IsState, normSq, Normalized, Complex.normSq_eq_norm_sq]

omit [Fintype ι] in
/-- A Hamiltonian specified by real spectral data is Hermitian. -/
theorem diagHam_hermitian (lam : ι → ℝ) : (diagHam lam).IsHermitian :=
  isHermitian_diagonal_iff.mpr fun _ => by simp [IsSelfAdjoint, RCLike.star_def]

/-- The positive-sign convention in `unitaryEvolve` corresponds to negative
time in the library's Hamiltonian evolution. -/
theorem unitaryEvolve_unitary {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (t : ℝ) :
    unitaryEvolve A t ∈ unitaryGroup ι ℂ := by
  simpa only [unitaryEvolve, HamiltonianEvolution, Complex.ofReal_neg, neg_mul_neg,
    mul_comm Complex.I (t : ℂ)] using hamiltonianEvolution_unitary hA (-t)

/-- All three rotations in Eq. (124) preserve normalization. -/
theorem dbqiteNext_isState (lam : ι → ℝ) {ψ : ι → ℂ} (hψ : IsState ψ) (s : ℝ) :
    IsState (dbqiteNext lam s ψ) := by
  rw [isState_iff_normalized]
  exact normalized_applyGate (unitaryEvolve_unitary (diagHam_hermitian lam) _)
    (normalized_applyGate (unitaryEvolve_unitary (pureState_isHermitian ψ) _)
      (normalized_applyGate (unitaryEvolve_unitary (diagHam_hermitian lam) _)
        ((isState_iff_normalized ψ).mp hψ)))

/-- The factor multiplying the probability at energy `x` when the rotation
time is `t = √s`. The characteristic function is that of the input state. -/
def spectralResponse (lam : ι → ℝ) (ψ : ι → ℂ) (t x : ℝ) : ℝ :=
  Complex.normSq (1 + (Complex.exp ((t : ℂ) * Complex.I) - 1) * charFun lam ψ (-t) *
    Complex.exp (((t*x : ℝ) : ℂ) * Complex.I))

/-- Exact spectral probabilities for the reduced DB-QITE state update. -/
theorem weight_dbqiteNext (lam : ι → ℝ) {ψ : ι → ℂ} (hψ : IsState ψ) (s : ℝ) (i : ι) :
    weight (dbqiteNext lam s ψ) i =
      weight ψ i * spectralResponse lam ψ (Real.sqrt s) (lam i) := by
  rw [dbqite_next_eq_characteristic_update lam s ψ hψ, weight, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, diagonal_unitary_evolve_mul_vec, weight, spectralResponse,
    ← Complex.normSq_mul, Complex.ofReal_mul, mul_assoc (Real.sqrt s : ℂ) (lam i : ℂ),
    mul_comm (lam i : ℂ) Complex.I]
  congr 1
  ring

/-- Averaging the response against the input probabilities gives one. -/
theorem spectralResponse_average (lam : ι → ℝ) {ψ : ι → ℂ} (hψ : IsState ψ) (s : ℝ) :
    ∑ i, weight ψ i * spectralResponse lam ψ (Real.sqrt s) (lam i) = 1 := by
  simp_rw [← weight_dbqiteNext lam hψ s]
  exact dbqiteNext_isState lam hψ s

private def oscillation (t x z : ℝ) := Real.cos (t*(1+x-z)) - Real.cos (t*(x-z))

private theorem response_expansion (lam : ι → ℝ) (ψ : ι → ℂ) (t x : ℝ) :
    let c := (Complex.exp ((t : ℂ) * Complex.I) - 1) * charFun lam ψ (-t)
    spectralResponse lam ψ t x =
      1 + Complex.normSq c + 2 * ∑ i, weight ψ i * oscillation t x (lam i) := by
  intro c
  have he : (c * Complex.exp (((t*x : ℝ) : ℂ) * Complex.I)).re =
      ∑ i, weight ψ i * oscillation t x (lam i) := by
    have hφ := iterated_deriv_char_fun lam ψ 0 (-t)
    simp only [iteratedDeriv_zero, pow_zero, mul_one] at hφ
    unfold c
    rw [hφ, Finset.mul_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    let a := (t : ℂ) * Complex.I
    let b := ((-t : ℝ) : ℂ) * (Complex.I * (lam i : ℂ))
    let d := ((t*x : ℝ) : ℂ) * Complex.I
    have h₁ : a + b + d = ((t*(1+x-lam i) : ℝ) : ℂ) * Complex.I := by
      unfold a b d
      push_cast
      ring
    have h₂ : b + d = ((t*(x-lam i) : ℝ) : ℂ) * Complex.I := by
      unfold b d
      push_cast
      ring
    have hmul : (Complex.exp a - 1) * ((weight ψ i : ℂ) * Complex.exp b) * Complex.exp d =
        (weight ψ i : ℂ) * (Complex.exp (a+b+d) - Complex.exp (b+d)) := by
      rw [Complex.exp_add, Complex.exp_add, Complex.exp_add]
      ring
    change ((Complex.exp a - 1) * ((weight ψ i : ℂ) * Complex.exp b) * Complex.exp d).re = _
    rw [hmul, h₁, h₂, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.sub_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_re, oscillation]
  have hp : Complex.normSq (Complex.exp (((t*x : ℝ) : ℂ) * Complex.I)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  change Complex.normSq (1 + c * Complex.exp (((t*x : ℝ) : ℂ) * Complex.I)) = _
  rw [Complex.normSq_add, Complex.normSq_one, Complex.normSq_mul, hp, mul_one,
    one_mul, Complex.conj_re, he]

private def factor (t a b z : ℝ) :=
  Real.sinc (t / 2) * Real.sinc (t * (a - b) / 2) *
    Real.cos (t * (1 + a + b - 2*z) / 2)

private theorem sin_as_sinc (x : ℝ) : Real.sin x = x * Real.sinc x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Real.sinc_of_ne_zero hx, mul_div_cancel₀ _ hx]

private theorem oscillation_sub (t a b z : ℝ) :
    oscillation t a z - oscillation t b z = -t^2 * (a-b) * factor t a b z := by
  have hcos (x : ℝ) : oscillation t x z =
      -2 * Real.sin (t * (1/2 + x-z)) * Real.sin (t / 2) := by
    rw [oscillation, Real.cos_sub_cos,
      show (t * (1+x-z) + t * (x-z)) / 2 = t * (1/2+x-z) by ring,
      show (t * (1+x-z) - t * (x-z)) / 2 = t / 2 by ring]
  rw [hcos a, hcos b, ← sub_mul, ← mul_sub, Real.sin_sub_sin]
  rw [show (t * (1/2 + a - z) - t * (1/2 + b - z)) / 2 = t * (a-b) / 2 by ring,
    show (t * (1/2 + a - z) + t * (1/2 + b - z)) / 2 =
      t * (1+a+b-2*z) / 2 by ring, sin_as_sinc (t/2), sin_as_sinc (t*(a-b)/2), factor]
  ring

/-- A global quadratic estimate for the normalized sine. -/
theorem sinc_error (x : ℝ) : 1 - Real.sinc x ≤ x^2 / 6 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Real.sinc_of_ne_zero hx]
  calc
    _ ≤ |1 - Real.sin x / x| := le_abs_self _
    _ = |x - Real.sin x| / |x| := by rw [← abs_div, sub_div, div_self hx]
    _ ≤ (|x| ^ 3 / 6) / |x| := div_le_div_of_nonneg_right (Real.abs_sub_sin_le x) (abs_nonneg _)
    _ = x ^ 2 / 6 := by
      rw [div_right_comm, pow_succ, mul_div_cancel_right₀ _ (abs_ne_zero.mpr hx), sq_abs]

private theorem factor_bounds (t a b z L : ℝ) (hL : 1 ≤ L)
    (hab : |a-b| ≤ L) (haz : |a-z| ≤ L) (hbz : |b-z| ≤ L) :
    factor t a b z ∈ Set.Icc (1 - 5/4 * t^2 * L^2) 1 := by
  let x := t / 2
  let y := t * (a-b) / 2
  let u := t * (1+a+b-2*z) / 2
  have hxy : |Real.sinc x * Real.sinc y| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one y)).trans
      (Real.abs_sinc_le_one x)
  have hall : |factor t a b z| ≤ 1 := by
    rw [factor, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one u)).trans hxy
  refine ⟨?_, (abs_le.mp hall).2⟩
  have hu : |1+a+b-2*z| ≤ 3*L := by
    rw [abs_le] at haz hbz ⊢
    constructor <;> linarith
  have h₁ : x^2 ≤ t^2*L^2/4 := by
    unfold x
    nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hL) (sq_nonneg t)]
  have h₂ : y^2 ≤ t^2*L^2/4 := by
    unfold y
    have hh := pow_le_pow_left₀ (abs_nonneg _) hab 2
    rw [sq_abs] at hh
    nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg t)]
  have h₃ : u^2 ≤ 9 * t^2*L^2/4 := by
    unfold u
    have hh := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs] at hh
    nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg t)]
  have hxy' : 1 - Real.sinc x * Real.sinc y ≤ x^2/6 + y^2/6 := by
    linarith only [sinc_error x, sinc_error y,
      mul_nonneg (sub_nonneg.mpr (Real.sinc_le_one x)) (sub_nonneg.mpr (Real.sinc_le_one y))]
  change 1 - 5/4*t^2*L^2 ≤ Real.sinc x * Real.sinc y * Real.cos u
  linarith only [h₁, h₂, h₃, hxy', Real.one_sub_sq_div_two_le_cos (x := u),
    mul_nonneg (sub_nonneg.mpr (abs_le.mp hxy).2) (sub_nonneg.mpr (Real.cos_le_one u)),
    mul_nonneg (sq_nonneg t) (sq_nonneg L)]

/-- The probability multiplier has an exact secant formula on any interval
of spectral width at most `L ≥ 1`. The coefficient is within `5 t² L² / 4`
of one and never exceeds one. This includes equal energies and `t = 0`. -/
theorem spectralResponse_difference (lam : ι → ℝ) {ψ : ι → ℂ} (hψ : IsState ψ)
    {l L : ℝ} (hL : 1 ≤ L) (hlam : ∀ i, lam i ∈ Set.Icc l (l+L)) (t : ℝ)
    {a b : ℝ} (ha : a ∈ Set.Icc l (l+L)) (hb : b ∈ Set.Icc l (l+L)) :
    ∃ d ∈ Set.Icc (1 - 5/4 * t^2 * L^2) 1,
      spectralResponse lam ψ t a - spectralResponse lam ψ t b = -2*t^2*(a-b)*d := by
  have width {u v : ℝ} (hu : u ∈ Set.Icc l (l+L)) (hv : v ∈ Set.Icc l (l+L)) :
      |u-v| ≤ L := by
    rw [abs_le]
    constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
  have bounds (i : ι) := factor_bounds t a b (lam i) L hL (width ha hb)
    (width ha (hlam i)) (width hb (hlam i))
  have mass : ∑ i, weight ψ i = 1 := hψ
  refine ⟨∑ i, weight ψ i * factor t a b (lam i), ⟨?_, ?_⟩, ?_⟩
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (bounds i).1 (weight_nonneg ψ i))
    rwa [← Finset.sum_mul, mass, one_mul] at h
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      mul_le_of_le_one_right (weight_nonneg ψ i) (bounds i).2)
    exact h.trans_eq mass
  · rw [response_expansion, response_expansion]
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_sub, oscillation_sub]
    ring

end Qatlib.Papers.ImagDBrak24.MainResults
