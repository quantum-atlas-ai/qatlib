/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.CompQSPBernt25.MainResults.ExteriorSchwarz
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Polynomial.Eval.Subring
public import Qatlib.Papers.CompQSPBernt25.MainResults.RealComplement
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section

/-!
# Real Laurent QSP synthesis

[Berntson and Sünderhauf, arXiv:2406.04246v2](https://arxiv.org/pdf/2406.04246v2),
Appendix A.1, equations (A.9)–(A.11). A bounded real Laurent input can be
encoded as an ordinary polynomial in the squared spectral variable. A real
complement then allows one X rotation and one signal to be stripped at each step.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Polynomial Matrix Complex

namespace Qatlib.Papers.CompQSPBernt25.MainResults

/-- Each coefficient of a conjugation-invariant polynomial is the image of
its real part. -/
private theorem coeff_ofReal_eq {P : ℂ[X]} (hP : P.map (starRingEnd ℂ) = P) (j : ℕ) :
    Complex.ofReal (P.coeff j).re = P.coeff j := by
  have hc : (P.map (starRingEnd ℂ)).coeff j = P.coeff j :=
    congrArg (fun A : ℂ[X] => A.coeff j) hP
  rw [coeff_map] at hc
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp hc
  rw [hr, Complex.ofReal_re]

/-- Polar coordinates of a nonzero real pair use an argument in the source
phase interval. -/
private theorem phase_of_real_pair (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ θ ∈ Set.Ioc (-Real.pi) Real.pi, ∃ r : ℝ,
      r ≠ 0 ∧ a = Real.cos θ * r ∧ b = Real.sin θ * r := by
  let t : ℂ := ⟨a, b⟩
  have ht : t ≠ 0 := by
    intro he
    have ha : a = 0 := congrArg Complex.re he
    have hb : b = 0 := congrArg Complex.im he
    exact h.elim (fun hn => hn ha) (fun hn => hn hb)
  have hn := norm_ne_zero_iff.mpr ht
  refine ⟨t.arg, Complex.arg_mem_Ioc _, ‖t‖, hn, ?_, ?_⟩
  · rw [Complex.cos_arg ht]
    exact ((div_mul_cancel₀ a hn)).symm
  · rw [Complex.sin_arg]
    exact ((div_mul_cancel₀ b hn)).symm

/-- Orthogonality of the extreme coefficient pairs permits a real rotation
that clears the first constant coefficient and the second top coefficient. -/
private theorem phase_clears_extreme_coefficients
    (a₀ b₀ a₁ b₁ : ℝ) (h : a₀ * a₁ + b₀ * b₁ = 0) :
    ∃ θ ∈ Set.Ioc (-Real.pi) Real.pi,
      Real.cos θ * a₀ + Real.sin θ * b₀ = 0 ∧
      Real.cos θ * b₁ - Real.sin θ * a₁ = 0 := by
  by_cases h₁ : a₁ ≠ 0 ∨ b₁ ≠ 0
  · obtain ⟨θ, hθ, r, hr, ha, hb⟩ := phase_of_real_pair a₁ b₁ h₁
    refine ⟨θ, hθ, ?_, ?_⟩
    · apply (mul_eq_zero.mp ?_).resolve_right hr
      rw [ha, hb] at h
      linear_combination h
    · rw [ha, hb]
      ring
  · push Not at h₁
    by_cases h₀ : b₀ ≠ 0 ∨ -a₀ ≠ 0
    · obtain ⟨θ, hθ, r, _, hb, ha'⟩ := phase_of_real_pair b₀ (-a₀) h₀
      have ha : a₀ = - (Real.sin θ * r) := neg_eq_iff_eq_neg.mp ha'
      refine ⟨θ, hθ, ?_, by simp [h₁.1, h₁.2]⟩
      rw [ha, hb]
      ring
    · push Not at h₀
      have ha : a₀ = 0 := neg_eq_zero.mp h₀.2
      exact ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩,
        by simp [ha], by simp [h₁.1, h₁.2]⟩

/-- Real rotations preserve the sum of squared complex norms. -/
private theorem norm_sq_real_rotation (a b : ℂ) (θ : ℝ) :
    ‖(Real.cos θ : ℂ) * a + (Real.sin θ : ℂ) * b‖^2 +
      ‖(Real.cos θ : ℂ) * b - (Real.sin θ : ℂ) * a‖^2 = ‖a‖^2 + ‖b‖^2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  linear_combination (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2) *
    Real.cos_sq_add_sin_sq θ

/-- One reverse real-QSP layer strips one degree from a complementary pair.
For a vanishing leading pair the constant pair determines the stripping
rotation, so the theorem also applies to intermediate degree drops. -/
private theorem strip_real_complement {d : ℕ} {P Q : ℂ[X]}
    (hP : P.map (starRingEnd ℂ) = P) (hQ : Q.map (starRingEnd ℂ) = Q)
    (hp : P.natDegree ≤ d + 1) (hq : Q.natDegree ≤ d + 1)
    (hu : ∀ u : ℂ, ‖u‖ = 1 → ‖P.eval u‖^2 + ‖Q.eval u‖^2 = 1) :
    ∃ θ ∈ Set.Ioc (-Real.pi) Real.pi, ∃ (A B : ℂ[X]),
      A.map (starRingEnd ℂ) = A ∧ B.map (starRingEnd ℂ) = B ∧
      A.natDegree ≤ d ∧ B.natDegree ≤ d ∧
      (∀ u : ℂ, ‖u‖ = 1 → ‖A.eval u‖^2 + ‖B.eval u‖^2 = 1) ∧
      P = C (Real.cos θ : ℂ) * (X * A) - C (Real.sin θ : ℂ) * B ∧
      Q = C (Real.sin θ : ℂ) * (X * A) + C (Real.cos θ : ℂ) * B := by
  have hend := congrArg (fun A : ℂ[X] => A.coeff 0)
    (circle_completion_reflect_identity hp hq hu)
  simp only [coeff_X_pow, Nat.zero_ne_add_one, ite_false, coeff_add, mul_coeff_zero,
    coeff_reflect, revAt_zero, hP, hQ] at hend
  have hreal : (P.coeff 0).re * (P.coeff (d + 1)).re +
      (Q.coeff 0).re * (Q.coeff (d + 1)).re = 0 := by
    rw [← coeff_ofReal_eq hP 0, ← coeff_ofReal_eq hQ 0,
      ← coeff_ofReal_eq hP (d + 1), ← coeff_ofReal_eq hQ (d + 1)] at hend
    exact_mod_cast hend.symm
  obtain ⟨θ, hθ, hzero, htop⟩ := phase_clears_extreme_coefficients
    (P.coeff 0).re (Q.coeff 0).re (P.coeff (d + 1)).re (Q.coeff (d + 1)).re hreal
  let c : ℂ := Real.cos θ
  let s : ℂ := Real.sin θ
  have hcs : c^2 + s^2 = 1 := by
    dsimp [c, s]
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hsc : (starRingEnd ℂ) c = c := Complex.conj_ofReal _
  have hss : (starRingEnd ℂ) s = s := Complex.conj_ofReal _
  let R := C c * P + C s * Q
  let B := C c * Q - C s * P
  have hr0 : R.coeff 0 = 0 := by
    simp only [R, coeff_add, coeff_C_mul]
    rw [← coeff_ofReal_eq hP 0, ← coeff_ofReal_eq hQ 0]
    dsimp [c, s]
    exact_mod_cast hzero
  obtain ⟨A, hA⟩ := X_dvd_iff.mpr hr0
  have hsR : R.map (starRingEnd ℂ) = R := by
    simp only [R, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hP, hQ, hsc, hss]
  have hsB : B.map (starRingEnd ℂ) = B := by
    simp only [B, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, hP, hQ, hsc, hss]
  have hsA : A.map (starRingEnd ℂ) = A := by
    apply mul_left_cancel₀ (X_ne_zero (R := ℂ))
    have he := hsR
    rw [hA, Polynomial.map_mul, Polynomial.map_X] at he
    exact he
  have hdegR : R.natDegree ≤ d + 1 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hp)
      ((natDegree_C_mul_le _ _).trans hq))
  have hdegA : A.natDegree ≤ d := by
    by_cases ha : A = 0
    · simp [ha]
    rw [hA, natDegree_X_mul ha] at hdegR
    omega
  have hdegB : B.natDegree ≤ d := by
    have hb : B.natDegree ≤ d + 1 :=
      (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hq)
        ((natDegree_C_mul_le _ _).trans hp))
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    by_cases he : k = d + 1
    · subst k
      simp only [B, coeff_sub, coeff_C_mul]
      rw [← coeff_ofReal_eq hP (d + 1), ← coeff_ofReal_eq hQ (d + 1)]
      dsimp [c, s]
      exact_mod_cast htop
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨θ, hθ, A, B, hsA, hsB, hdegA, hdegB, ?_, ?_, ?_⟩
  · intro u huz
    have hn : ‖R.eval u‖ = ‖A.eval u‖ := by simp [hA, huz]
    rw [← hn]
    simp only [R, B, eval_add, eval_sub, eval_mul, eval_C]
    rw [norm_sq_real_rotation _ _ θ, hu u huz]
  · change P = C c * (X * A) - C s * B
    rw [← hA]
    calc
      P = C (c^2 + s^2) * P := by rw [hcs, map_one, one_mul]
      _ = C c * R - C s * B := by simp only [R, B, map_add, map_pow]; ring
  · change Q = C s * (X * A) + C c * B
    rw [← hA]
    calc
      Q = C (c^2 + s^2) * Q := by rw [hcs, map_one, one_mul]
      _ = C s * R + C c * B := by simp only [R, B, map_add, map_pow]; ring

/-- The X rotation in (A.11) and (A.15), using the source angle convention. -/
def sourceLaurentXRotation (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.ofReal (Real.cos θ), Complex.I * Complex.ofReal (Real.sin θ);
     Complex.I * Complex.ofReal (Real.sin θ), Complex.ofReal (Real.cos θ)]

/-- The one-query Laurent signal with the forward and inverse spectral values
on the two diagonal entries. -/
def sourceLaurentSignal (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z, 0; 0, z⁻¹]

/-- The source Laurent QSP product with one initial X rotation and one
signal followed by an X rotation for each remaining phase. -/
def sourceLaurentQspWord (z : ℂ) (θ₀ : ℝ) (phases : List ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  sourceLaurentXRotation θ₀ *
    (phases.map fun θ => sourceLaurentSignal z * sourceLaurentXRotation θ).prod

/-- A final phase appends one signal and one X rotation to the realized word. -/
private theorem source_laurent_qsp_word_append (z : ℂ) (θ₀ : ℝ)
    (phases : List ℝ) (θ : ℝ) :
    sourceLaurentQspWord z θ₀ (phases ++ [θ]) =
      sourceLaurentQspWord z θ₀ phases * sourceLaurentSignal z *
        sourceLaurentXRotation θ := by
  simp [sourceLaurentQspWord, List.prod_append, mul_assoc]

/-- The top row after one appended signal and rotation, entry by entry. -/
private theorem source_laurent_layer_first_row (M : Matrix (Fin 2) (Fin 2) ℂ)
    (z : ℂ) (θ : ℝ) :
    (M * sourceLaurentSignal z * sourceLaurentXRotation θ) 0 0 =
      M 0 0 * z * (Real.cos θ : ℂ) + M 0 1 * z⁻¹ * (Complex.I * (Real.sin θ : ℂ)) ∧
    (M * sourceLaurentSignal z * sourceLaurentXRotation θ) 0 1 =
      M 0 0 * z * (Complex.I * (Real.sin θ : ℂ)) + M 0 1 * z⁻¹ * (Real.cos θ : ℂ) := by
  constructor <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, sourceLaurentSignal, sourceLaurentXRotation]

/-- The first row of a Laurent QSP word realizes any pair of real complementary
polynomials after squaring the spectral variable and clearing the inverse power.
The word contains the prescribed number of signal layers. -/
theorem exists_source_laurent_qsp_word_first_row (d : ℕ) (P Q : ℂ[X])
    (hP : P.map (starRingEnd ℂ) = P) (hQ : Q.map (starRingEnd ℂ) = Q)
    (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d)
    (hu : ∀ u : ℂ, ‖u‖ = 1 → ‖P.eval u‖^2 + ‖Q.eval u‖^2 = 1) :
    ∃ θ₀ ∈ Set.Ioc (-Real.pi) Real.pi, ∃ phases : List ℝ,
      phases.length = d ∧ (∀ θ ∈ phases, θ ∈ Set.Ioc (-Real.pi) Real.pi) ∧
      ∀ z : ℂ, ‖z‖ = 1 →
        z^d * sourceLaurentQspWord z θ₀ phases 0 0 = P.eval (z^2) ∧
        z^d * sourceLaurentQspWord z θ₀ phases 0 1 = Complex.I * Q.eval (z^2) := by
  induction d generalizing P Q with
  | zero =>
    let t : ℂ := ⟨(P.coeff 0).re, (Q.coeff 0).re⟩
    have ht : ‖t‖ = 1 := by
      have he := hu 1 (by simp)
      have hp0 := eq_C_of_natDegree_le_zero hp
      have hq0 := eq_C_of_natDegree_le_zero hq
      rw [hp0, hq0, eval_C, eval_C, ← coeff_ofReal_eq hP 0, ← coeff_ofReal_eq hQ 0] at he
      have hsq : ‖t‖^2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simpa [t, Complex.norm_real, sq_abs, pow_two] using he
      nlinarith [norm_nonneg t]
    have ht₀ : t ≠ 0 := norm_ne_zero_iff.mp (by rw [ht]; norm_num)
    have hc : Complex.ofReal (Real.cos t.arg) = P.coeff 0 := by
      rw [Complex.cos_arg ht₀, ht, div_one]
      exact coeff_ofReal_eq hP 0
    have hs : Complex.ofReal (Real.sin t.arg) = Q.coeff 0 := by
      rw [Complex.sin_arg, ht, div_one]
      exact coeff_ofReal_eq hQ 0
    refine ⟨t.arg, Complex.arg_mem_Ioc t, [], rfl, by simp, fun z _ => ⟨?_, ?_⟩⟩
    · conv_rhs => rw [eq_C_of_natDegree_le_zero hp, eval_C]
      simpa [sourceLaurentQspWord, sourceLaurentXRotation] using hc
    · conv_rhs => rw [eq_C_of_natDegree_le_zero hq, eval_C]
      simp [sourceLaurentQspWord, sourceLaurentXRotation, hs]
  | succ d ih =>
    obtain ⟨θ, hθ, A, B, hAs, hBs, hA, hB, hAB, hPe, hQe⟩ :=
      strip_real_complement hP hQ hp hq hu
    obtain ⟨θ₀, hθ₀, phases, hl, hph, hentries⟩ := ih A B hAs hBs hA hB hAB
    refine ⟨θ₀, hθ₀, phases ++ [θ], by simp [hl], ?_, ?_⟩
    · intro φ hφ
      rcases List.mem_append.mp hφ with hφ | hφ
      · exact hph φ hφ
      · simpa using (List.mem_singleton.mp hφ) ▸ hθ
    · intro z hz
      have hz₀ : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
      obtain ⟨ha, hb⟩ := hentries z hz
      let M := sourceLaurentQspWord z θ₀ phases
      have hm₀ : z^d * M 0 0 = A.eval (z^2) := ha
      have hm₁ : z^d * M 0 1 = Complex.I * B.eval (z^2) := hb
      have hsignal₀ : z^(d+1) * (M 0 0 * z) = z^2 * A.eval (z^2) := by
        rw [← hm₀, pow_succ]
        ring
      have hsignal₁ : z^(d+1) * (M 0 1 * z⁻¹) = Complex.I * B.eval (z^2) := by
        rw [← hm₁, pow_succ]
        calc
          _ = z^d * M 0 1 * (z * z⁻¹) := by ring
          _ = _ := by rw [mul_inv_cancel₀ hz₀, mul_one]
      obtain ⟨he₀, he₁⟩ := source_laurent_layer_first_row M z θ
      rw [source_laurent_qsp_word_append]
      change z^(d+1) * _ = _ ∧ z^(d+1) * _ = _
      constructor
      · rw [he₀, mul_add, ← mul_assoc, ← mul_assoc (z^(d+1)) (M 0 1 * z⁻¹),
          hsignal₀, hsignal₁, hPe]
        simp only [eval_sub, eval_mul, eval_C, eval_X]
        rw [show Complex.I * B.eval (z^2) * (Complex.I * (Real.sin θ : ℂ)) =
          (Complex.I * Complex.I) * B.eval (z^2) * (Real.sin θ : ℂ) by ring,
          Complex.I_mul_I]
        ring
      · rw [he₁, mul_add, ← mul_assoc, ← mul_assoc (z^(d+1)) (M 0 1 * z⁻¹),
          hsignal₀, hsignal₁, hQe]
        simp only [eval_add, eval_mul, eval_C, eval_X]
        ring

/-- A unit-circle signal has inverse given by complex conjugation. -/
private theorem star_unit_signal (z : ℂ) (hz : ‖z‖ = 1) : star z = z⁻¹ := by
  have hz₀ : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  apply mul_right_cancel₀ hz₀
  rw [inv_mul_cancel₀ hz₀]
  change (starRingEnd ℂ) z * z = 1
  rw [Complex.conj_mul', hz]
  norm_num

/-- Matrices of the source conjugate form are closed under multiplication. -/
private theorem source_conjugate_form_mul (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (ha : A 1 0 = -star (A 0 1) ∧ A 1 1 = star (A 0 0))
    (hb : B 1 0 = -star (B 0 1) ∧ B 1 1 = star (B 0 0)) :
    (A * B) 1 0 = -star ((A * B) 0 1) ∧ (A * B) 1 1 = star ((A * B) 0 0) := by
  constructor <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2, star_add,
      star_mul, star_neg, star_star] <;> ring

/-- The bottom row of the actual Laurent QSP word is fixed by conjugating
the top row on the unit circle. -/
private theorem source_laurent_qsp_word_second_row (z : ℂ) (hz : ‖z‖ = 1)
    (θ₀ : ℝ) (phases : List ℝ) :
    (sourceLaurentQspWord z θ₀ phases) 1 0 =
        -star ((sourceLaurentQspWord z θ₀ phases) 0 1) ∧
      (sourceLaurentQspWord z θ₀ phases) 1 1 =
        star ((sourceLaurentQspWord z θ₀ phases) 0 0) := by
  have hrot (θ : ℝ) :
      sourceLaurentXRotation θ 1 0 = -star (sourceLaurentXRotation θ 0 1) ∧
      sourceLaurentXRotation θ 1 1 = star (sourceLaurentXRotation θ 0 0) := by
    have hc : (starRingEnd ℂ) (Complex.cos (θ : ℂ)) = Complex.cos (θ : ℂ) := by
      rw [← Complex.cos_conj, Complex.conj_ofReal]
    have hs : (starRingEnd ℂ) (Complex.sin (θ : ℂ)) = Complex.sin (θ : ℂ) := by
      rw [← Complex.sin_conj, Complex.conj_ofReal]
    simp [sourceLaurentXRotation, hc, hs]
  have hsignal : sourceLaurentSignal z 1 0 = -star (sourceLaurentSignal z 0 1) ∧
      sourceLaurentSignal z 1 1 = star (sourceLaurentSignal z 0 0) := by
    simp [sourceLaurentSignal, star_unit_signal z hz]
  induction phases using List.reverseRecOn with
  | nil => simpa [sourceLaurentQspWord] using hrot θ₀
  | append_singleton phases θ ih =>
    rw [source_laurent_qsp_word_append]
    exact source_conjugate_form_mul _ _ (source_conjugate_form_mul _ _ ih hsignal) (hrot θ)

/-- Evaluates a real Laurent polynomial at a nonzero spectral value. -/
def evalSourceRealLaurent (G : LaurentPolynomial ℝ) (z : ℂˣ) : ℂ :=
  LaurentPolynomial.eval₂ Complex.ofRealHom z G

/-- Encodes an ordinary real polynomial as the Laurent polynomial
`z^(-d) Q(z^2)`. -/
def encodeSourceRealLaurent (Q : ℝ[X]) (d : ℕ) : LaurentPolynomial ℝ :=
  LaurentPolynomial.T (-(d : ℤ)) * Polynomial.toLaurent (Q.comp (X^2))

/-- The encoded complement is evaluated by squaring the input and multiplying
by its inverse to the chosen degree. -/
theorem eval_encode_source_real_laurent (Q : ℝ[X]) (d : ℕ) (z : ℂˣ) :
    evalSourceRealLaurent (encodeSourceRealLaurent Q d) z =
      ((z : ℂ)⁻¹)^d * (Q.map Complex.ofRealHom).eval ((z : ℂ)^2) := by
  simp only [evalSourceRealLaurent, encodeSourceRealLaurent, map_mul,
    LaurentPolynomial.eval₂_T_neg_n, LaurentPolynomial.eval₂_toLaurent,
    Polynomial.eval₂_comp, Polynomial.eval₂_X_pow, Polynomial.eval_map, Units.val_inv_eq_inv_val]

/-- Every polynomial fixed by conjugation is obtained by mapping a real
polynomial along the complex embedding. -/
private theorem exists_preimage_of_conj_fixed (Q : ℂ[X]) (hQ : Q.map (starRingEnd ℂ) = Q) :
    ∃ R : ℝ[X], R.map Complex.ofRealHom = Q := by
  have he : Q ∈ (Polynomial.mapRingHom Complex.ofRealHom).range := by
    rw [Polynomial.mem_map_range]
    intro k
    exact ⟨(Q.coeff k).re, coeff_ofReal_eq hQ k⟩
  exact he

/-- The normalized real Laurent complement satisfies the source conjugation
identity on the unit circle. -/
private theorem real_laurent_conjugate (Q : ℝ[X]) (d : ℕ) (z : ℂˣ)
    (hz : ‖(z : ℂ)‖ = 1) :
    star (evalSourceRealLaurent (encodeSourceRealLaurent Q d) z) =
      evalSourceRealLaurent (encodeSourceRealLaurent Q d) z⁻¹ := by
  let R := Q.map Complex.ofRealHom
  have hr : R.map (starRingEnd ℂ) = R := by
    ext k
    simp only [R, coeff_map]
    exact Complex.conj_ofReal _
  have hc := Qatlib.Papers.CompQSPBernt25.MainResults.eval_star_of_map_conj_eq R hr
    ((z : ℂ)^2)
  rw [star_pow, star_unit_signal _ hz] at hc
  simp only [eval_encode_source_real_laurent, Units.val_inv_eq_inv_val, inv_inv,
    star_mul, star_pow, star_inv₀, star_unit_signal _ hz]
  rw [← hc, mul_comm]

/-- A real ordinary polynomial bounded on the unit circle admits an actual
Laurent QSP word with one initial phase and `d` signal-and-phase layers,
together with a real Laurent complement. The response is evaluated through
the source spectral change `z ↦ z²`. -/
theorem exists_source_laurent_qsp_word (P : ℂ[X]) (d : ℕ)
    (hP : P.map (starRingEnd ℂ) = P) (hp : P.natDegree ≤ d)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1) :
    ∃ G : LaurentPolynomial ℝ, ∃ θ₀ ∈ Set.Ioc (-Real.pi) Real.pi,
      ∃ phases : List ℝ,
        phases.length = d ∧ (∀ θ ∈ phases, θ ∈ Set.Ioc (-Real.pi) Real.pi) ∧
        ∀ z : ℂˣ, ‖(z : ℂ)‖ = 1 →
          let F := ((z : ℂ)⁻¹)^d * P.eval ((z : ℂ)^2)
          let F' := (z : ℂ)^d * P.eval (((z : ℂ)⁻¹)^2)
          ‖F‖^2 + ‖evalSourceRealLaurent G z‖^2 = 1 ∧
          sourceLaurentQspWord z θ₀ phases =
            !![F, Complex.I * evalSourceRealLaurent G z;
               Complex.I * evalSourceRealLaurent G z⁻¹, F'] := by
  obtain ⟨Q, hc, hQ⟩ := Qatlib.Papers.CompQSPBernt25.MainResults.exists_real_boundaryCanonical
    P d hP hp hb
  obtain ⟨R, hR⟩ := exists_preimage_of_conj_fixed Q hQ
  obtain ⟨θ₀, hθ₀, phases, hlen, hph, hh⟩ :=
    exists_source_laurent_qsp_word_first_row d P Q hP hQ hp hc.1 hc.2.1
  refine ⟨encodeSourceRealLaurent R d, θ₀, hθ₀, phases, hlen, hph, ?_⟩
  intro z hz
  have hz₀ : (z : ℂ) ≠ 0 := Units.ne_zero z
  have hsq : ‖(z : ℂ)^2‖ = 1 := by simp [hz]
  obtain ⟨h₀, h₁⟩ := hh z hz
  have hcancel : ((z : ℂ)⁻¹)^d * (z : ℂ)^d = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hz₀, one_pow]
  have h00 : sourceLaurentQspWord z θ₀ phases 0 0 =
      ((z : ℂ)⁻¹)^d * P.eval ((z : ℂ)^2) := by
    rw [← h₀, ← mul_assoc, hcancel, one_mul]
  have h01 : sourceLaurentQspWord z θ₀ phases 0 1 =
      Complex.I * evalSourceRealLaurent (encodeSourceRealLaurent R d) z := by
    rw [eval_encode_source_real_laurent, hR, ← mul_left_comm, ← h₁, ← mul_assoc,
      hcancel, one_mul]
  obtain ⟨h10, h11⟩ := source_laurent_qsp_word_second_row z hz θ₀ phases
  have h10' : sourceLaurentQspWord z θ₀ phases 1 0 =
      Complex.I * evalSourceRealLaurent (encodeSourceRealLaurent R d) z⁻¹ := by
    rw [h10, h01, star_mul, real_laurent_conjugate R d z hz]
    simp [mul_comm]
  have h11' : sourceLaurentQspWord z θ₀ phases 1 1 =
      (z : ℂ)^d * P.eval (((z : ℂ)⁻¹)^2) := by
    rw [h11, h00, star_mul, star_pow, star_inv₀, star_unit_signal _ hz, inv_inv,
      ← Qatlib.Papers.CompQSPBernt25.MainResults.eval_star_of_map_conj_eq P hP, star_pow,
      star_unit_signal _ hz, mul_comm]
  constructor
  · simpa [eval_encode_source_real_laurent, hR, hz] using hc.2.1 ((z : ℂ)^2) hsq
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10', h11']

end Qatlib.Papers.CompQSPBernt25.MainResults
