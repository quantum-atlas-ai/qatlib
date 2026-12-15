/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.GeneralOrder.CommutatorTaylorJets
public import Qatlib.Papers.GroundDBrak24.MainResults.HigherOrder
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Taylor coefficients of the higher-order double-bracket step

In [GroundDBrak24], Eq. (25), the inverse five-factor word acts by successive
conjugation. The golden-ratio equation cancels its cubic defect on the
Hamiltonian being rotated. Applying the conjugation remainder bound with
the square-root step proves the local second-order estimate for
`Qatlib.Papers.GroundDBrak24.MainResults.HigherOrder.hoDefect`.
The bound is local in the step size for any fixed finite Hermitian
Hamiltonian and Hermitian generator.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

noncomputable section

namespace Qatlib.Papers.GroundDBrak24.MainResults

open Qatlib.Concepts.TrotterFormula.GeneralOrder
open Qatlib.Concepts.TrotterFormula.GeneralOrder.ConjugationWordRemainders
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.GroundDBrak24.MainResults.HigherOrder
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators NNReal

variable {I : Type} [Fintype I]

/-- Generators read from the adjoint of the five rotations in Eq. (25).
The real parameter is left abstract to expose the scalar cubic defect. -/
def higherAdjointGenerators (p : ℝ) (X Y : Matrix I I ℂ) : List (Matrix I I ℂ) :=
  [(-1 : ℝ) • X, (1-p) • Y, (p+1) • X, (-1 : ℝ) • Y, (-p) • X]

/-- A real scalar factors out of the left commutator argument. -/
private theorem comm_real_smul_left (a : ℝ) (X B : Matrix I I ℂ) :
    pfComm (a • X) B = a • pfComm X B := by
  simp only [pfComm, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- A real scalar factors out of the right commutator argument. -/
private theorem comm_real_smul_right (a : ℝ) (X B : Matrix I I ℂ) :
    pfComm X (a • B) = a • pfComm X B := by
  simp only [pfComm, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- Commutation by a fixed matrix is additive. -/
private theorem comm_add_right (X B C : Matrix I I ℂ) :
    pfComm X (B + C) = pfComm X B + pfComm X C := by
  simp only [pfComm, mul_add, add_mul]
  abel

/-- The commutator with the zero matrix vanishes. -/
private theorem comm_zero_right (X : Matrix I I ℂ) : pfComm X 0 = 0 := by
  simp [pfComm]

/-- The zero-degree coefficient of the empty word is the input matrix. -/
private theorem coeff_nil_zero (B : Matrix I I ℂ) : pfConjCoeff [] B 0 = B := rfl

/-- The empty word has no positive-degree coefficients. -/
private theorem coeff_nil_succ (B : Matrix I I ℂ) (n : ℕ) :
    pfConjCoeff [] B (n+1) = 0 := rfl

/-- Adding an outer conjugation preserves the constant coefficient. -/
private theorem coeff_cons_zero (X B : Matrix I I ℂ) (xs : List (Matrix I I ℂ)) :
    pfConjCoeff (X :: xs) B 0 = pfConjCoeff xs B 0 := by
  simp [pfConjCoeff]

/-- The linear coefficient adds the first commutator of the constant term. -/
private theorem coeff_cons_one (X B : Matrix I I ℂ) (xs : List (Matrix I I ℂ)) :
    pfConjCoeff (X :: xs) B 1 = pfConjCoeff xs B 1 + pfComm X (pfConjCoeff xs B 0) := by
  norm_num [pfConjCoeff, Fin.sum_univ_succ, pfAdPower_succ]

/-- The quadratic coefficient comes from the three degree splittings. -/
private theorem coeff_cons_two (X B : Matrix I I ℂ) (xs : List (Matrix I I ℂ)) :
    pfConjCoeff (X :: xs) B 2 = pfConjCoeff xs B 2 + pfComm X (pfConjCoeff xs B 1) +
      (2 : ℝ)⁻¹ • pfComm X (pfComm X (pfConjCoeff xs B 0)) := by
  norm_num [pfConjCoeff, Fin.sum_univ_succ, pfAdPower_succ, Nat.factorial]
  abel

/-- The cubic coefficient comes from the four degree splittings. -/
private theorem coeff_cons_three (X B : Matrix I I ℂ) (xs : List (Matrix I I ℂ)) :
    pfConjCoeff (X :: xs) B 3 = pfConjCoeff xs B 3 + pfComm X (pfConjCoeff xs B 2) +
      (2 : ℝ)⁻¹ • pfComm X (pfComm X (pfConjCoeff xs B 1)) +
      (6 : ℝ)⁻¹ • pfComm X (pfComm X (pfComm X (pfConjCoeff xs B 0))) := by
  norm_num [pfConjCoeff, Fin.sum_univ_succ, pfAdPower_succ, Nat.factorial]
  abel

/-- The first four coefficients of the adjoint word on a matrix commuting
with the Hamiltonian generator. The cubic term is proportional to the
defect in the defining quadratic equation for the golden ratio. -/
theorem higher_adjoint_coefficients (p : ℝ) (X Y B : Matrix I I ℂ) (hY : pfComm Y B = 0) :
    let word := higherAdjointGenerators p X Y
    pfConjCoeff word B 0 = B ∧
    pfConjCoeff word B 1 = 0 ∧
    pfConjCoeff word B 2 = pfComm Y (pfComm X B) ∧
    pfConjCoeff word B 3 =
      (p^2 + p - 1) • pfComm X (pfComm Y (pfComm X B)) +
      ((1 - p - p^2)/2) • pfComm Y (pfComm X (pfComm X B)) +
      ((1 - p - p^2)/2) • pfComm Y (pfComm Y (pfComm X B)) := by
  dsimp only
  simp only [higherAdjointGenerators, coeff_cons_zero, coeff_cons_one, coeff_cons_two,
    coeff_cons_three, coeff_nil_zero, coeff_nil_succ, comm_real_smul_left,
    comm_real_smul_right, comm_add_right, comm_zero_right, hY, smul_add, smul_smul,
    smul_zero, add_zero, zero_add]
  exact ⟨True.intro, by module, by module, by module⟩

variable [DecidableEq I]

/-- If the input commutes with the second generator, Jacobi gives the oriented double commutator. -/
private theorem second_comm (X Y B : Matrix I I ℂ) (hY : pfComm Y B = 0) :
    pfComm Y (pfComm X B) = pfComm (pfComm Y X) B := by
  have jacobi : pfComm Y (pfComm X B) =
      pfComm (pfComm Y X) B + pfComm X (pfComm Y B) := by
    simp only [pfComm]
    noncomm_ring
  rw [jacobi, hY, comm_zero_right, add_zero]

/-- The golden-ratio relation makes the truncation through degree three exactly quadratic. -/
private theorem higher_trunc (p : ℝ) (X Y B : Matrix I I ℂ) (hY : pfComm Y B = 0)
    (hp : p^2 + p = 1) (r : ℝ) :
    pfConjTrunc (higherAdjointGenerators p X Y) B 4 r =
      B + r^2 • pfComm (pfComm Y X) B := by
  obtain ⟨h0, h1, h2, h3⟩ := higher_adjoint_coefficients p X Y B hY
  have hzero : pfConjCoeff (higherAdjointGenerators p X Y) B 3 = 0 := by
    rw [h3, sub_eq_zero.mpr hp, show (1 - p - p^2)/2 = 0 by linarith]
    simp
  norm_num [pfConjTrunc, Fin.sum_univ_succ, h0, h1, h2, hzero, second_comm X Y B hY]

omit [DecidableEq I] in
/-- The ideal commutator conjugation has the expected affine truncation. -/
private theorem ideal_trunc (C B : Matrix I I ℂ) (s : ℝ) :
    pfConjTrunc [C] B 2 s = B + s • pfComm C B := by
  norm_num [pfConjTrunc, Fin.sum_univ_succ, coeff_cons_zero, coeff_cons_one, pfConjCoeff]

/-- The square-root-scaled five-factor adjoint conjugation of Eq. (25) differs from
the ideal commutator conjugation by at most a constant times the square of the
nonnegative step. -/
theorem higher_conj_defect (p : ℝ) (X Y B : Matrix I I ℂ)
    (hY : pfComm Y B = 0) (hp : p^2 + p = 1) :
    ∃ c s₀ : ℝ, 0 < c ∧ 0 < s₀ ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ s₀ →
        ‖pfConjWord (higherAdjointGenerators p X Y) B (Real.sqrt s) -
          pfConjExp (pfComm Y X) B s‖ ≤ c * s^2 := by
  obtain ⟨c₁, r₀, hc₁, hr₀, h₁⟩ :=
    pfConjWord_remainder_order (higherAdjointGenerators p X Y) B 4
  obtain ⟨c₂, t₀, hc₂, ht₀, h₂⟩ := pfConjWord_remainder_order [pfComm Y X] B 2
  refine ⟨c₁+c₂, min (r₀^2) t₀, add_pos hc₁ hc₂, lt_min (pow_pos hr₀ _) ht₀, ?_⟩
  intro s hs hst
  have hr : |Real.sqrt s| ≤ r₀ := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq hr₀.le]
    exact Real.sqrt_le_sqrt (hst.trans (min_le_left _ _))
  have habs : |s| ≤ t₀ := by
    rw [abs_of_nonneg hs]
    exact hst.trans (min_le_right _ _)
  have hfour : |Real.sqrt s|^4 = s^2 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), show (4 : ℕ) = 2*2 by decide,
      pow_mul, Real.sq_sqrt hs]
  have hrbound := h₁ (Real.sqrt s) hr
  dsimp only at hrbound
  rw [higher_trunc p X Y B hY hp, Real.sq_sqrt hs, hfour] at hrbound
  have hsbound := h₂ s habs
  dsimp only at hsbound
  rw [ideal_trunc, abs_of_nonneg hs] at hsbound
  change ‖pfConjExp (pfComm Y X) B s - (B + s • pfComm (pfComm Y X) B)‖
    ≤ c₂*s^2 at hsbound
  let M := B + s • pfComm (pfComm Y X) B
  let A := pfConjWord (higherAdjointGenerators p X Y) B (Real.sqrt s)
  let C := pfConjExp (pfComm Y X) B s
  change ‖A-C‖ ≤ (c₁+c₂)*s^2
  calc
    ‖A-C‖ = ‖(A-M) - (C-M)‖ := by
      congr 1
      abel
    _ ≤ ‖A-M‖ + ‖C-M‖ := norm_sub_le _ _
    _ ≤ c₁*s^2 + c₂*s^2 := add_le_add hrbound hsbound
    _ = (c₁+c₂)*s^2 := (add_mul _ _ _).symm

/-- A real-time exponential of the imaginary generator equals the source rotation. -/
private theorem exp_rot {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    NormedSpace.exp (t • (Complex.I • A)) = evo A (t : ℂ) := by
  rw [evo, ← Complex.coe_smul, smul_smul, mul_comm (t : ℂ) Complex.I]

/-- Taking the adjoint reverses the time of a Hermitian rotation. -/
private theorem star_evo {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (t : ℝ) :
    star (evo A (t : ℂ)) = evo A ((-t : ℝ) : ℂ) := by
  change (NormedSpace.exp ((Complex.I * (t : ℂ)) • A))ᴴ =
    NormedSpace.exp ((Complex.I * ((-t : ℝ) : ℂ)) • A)
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hA.eq]
  push_cast
  simp [Complex.conj_I]

/-- A complex scalar factors out of the left commutator argument. -/
private theorem complex_comm_left {n : ℕ} (a : ℂ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    pfComm (a • A) B = a • pfComm A B := by
  simp only [pfComm, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- A complex scalar factors out of the right commutator argument. -/
private theorem complex_comm_right {n : ℕ} (a : ℂ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    pfComm A (a • B) = a • pfComm A B := by
  simp only [pfComm, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- The two imaginary generator factors give the source order of the commutator. -/
private theorem comm_ham {n : ℕ} (D H : Matrix (Fin n) (Fin n) ℂ) :
    pfComm (Complex.I • H) (Complex.I • D) = commutator D H := by
  rw [complex_comm_left, complex_comm_right, smul_smul, Complex.I_mul_I, neg_one_smul]
  exact neg_sub _ _

/-- Scaling a generator by a real coefficient rescales its rotation time. -/
private theorem signed_evo {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (a t : ℝ) :
    NormedSpace.exp (t • (a • (Complex.I • A))) = evo A ((t * a : ℝ) : ℂ) := by
  rw [smul_smul, exp_rot]

/-- Each row sum is bounded by the dimension times the Euclidean operator norm. -/
private theorem infinity_norm_le_dimension_mul_l2 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    opNorm A ≤ n * ‖A‖ := by
  have he : ∀ i j, ‖A i j‖ ≤ ‖A‖ := by
    intro i j
    let e : EuclideanSpace ℂ (Fin n) := PiLp.single 2 j (1 : ℂ)
    have h := A.l2_opNorm_mulVec e
    have hnorm : ‖e‖ = 1 := by simp [e]
    rw [hnorm, mul_one] at h
    have hc := (PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin n) ℂ).symm (A *ᵥ e)) i).trans h
    change ‖(A *ᵥ (⇑e)) i‖ ≤ ‖A‖ at hc
    simpa [e, ← PiLp.toLp_single, Matrix.mulVec_single_one] using hc
  let b : ℝ≥0 := ⟨n * ‖A‖, by positivity⟩
  have hs : ∀ i : Fin n, (∑ j : Fin n, ‖A i j‖₊) ≤ b := by
    intro i
    apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_sum, coe_nnnorm]
    change (∑ j : Fin n, ‖A i j‖) ≤ n * ‖A‖
    simpa using (Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => he i j))
  rw [show opNorm A = (((Finset.univ : Finset (Fin n)).sup
    fun i => ∑ j : Fin n, ‖A i j‖₊ : ℝ≥0) : ℝ) from Matrix.linfty_opNorm_def A]
  exact NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ => hs i)

/-- Conjugation by a matrix and its adjoint preserves Hermiticity. -/
private theorem hamiltonian_rotate {n : ℕ} (H0 Uk : Matrix (Fin n) (Fin n) ℂ)
    (hH0 : H0.IsHermitian) : (star Uk * H0 * Uk).IsHermitian := by
  have hstar : star H0 = H0 := hH0.eq
  change star (star Uk * H0 * Uk) = star Uk * H0 * Uk
  rw [star_mul, star_mul, star_star, hstar, mul_assoc]

/-- The locked five-factor update and the adjoint conjugation word give the same
defect matrix when the initial Hamiltonian and the rotation generator are Hermitian. -/
theorem ho_defect_eq_word {n : ℕ} (H0 D Uk : Matrix (Fin n) (Fin n) ℂ)
    (hH0 : H0.IsHermitian) (hD : D.IsHermitian) (s : ℝ) :
    let H := star Uk * H0 * Uk
    hoDefect H0 D Uk s =
      pfConjWord (higherAdjointGenerators goldPhi (Complex.I • D) (Complex.I • H)) H
        (Real.sqrt s) - pfConjExp (commutator D H) H s := by
  dsimp only
  let H := star Uk * H0 * Uk
  let r := Real.sqrt s
  let p := goldPhi
  have hH : H.IsHermitian := hamiltonian_rotate H0 Uk hH0
  have hstep : hoStep Uk H0 D s =
      Uk * evo D ((r * p : ℝ) : ℂ) * evo H (r : ℂ) *
        evo D ((-(r * (p+1)) : ℝ) : ℂ) * evo H ((-(r * (1-p)) : ℝ) : ℂ) *
        evo D (r : ℂ) := by
    simp only [hoStep, r, p, H, Complex.ofReal_mul, Complex.ofReal_neg]
  unfold hoDefect
  rw [hstep]
  change star _ * H0 * _ - rexp (commutator D H) s * H * rexp (commutator D H) (-s) =
    pfConjWord (higherAdjointGenerators p (Complex.I • D) (Complex.I • H)) H r -
      pfConjExp (commutator D H) H s
  simp only [star_mul, star_evo D hD, star_evo H hH, higherAdjointGenerators, pfConjWord,
    pfConjExp, signed_evo, rexp, mul_assoc, neg_neg, mul_neg, neg_mul, mul_one]
  simp only [H, mul_assoc]

/-- The original Eq. (25) defect, measured in the locked infinity operator norm,
is bounded by a constant times `s²` for sufficiently small nonnegative steps. -/
theorem ho_defect_quadratic {n : ℕ} (H0 D Uk : Matrix (Fin n) (Fin n) ℂ)
    (hH0 : H0.IsHermitian) (hD : D.IsHermitian) :
    ∃ c s₀ : ℝ, 0 < c ∧ 0 < s₀ ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ s₀ → opNorm (hoDefect H0 D Uk s) ≤ c*s^2 := by
  let H := star Uk * H0 * Uk
  have hcomm : pfComm (Complex.I • H) H = 0 := by
    rw [complex_comm_left]
    simp [pfComm]
  obtain ⟨c, s₀, hc, hs₀, hb⟩ :=
    higher_conj_defect goldPhi (Complex.I • D) (Complex.I • H) H hcomm goldPhi_sq_add
  refine ⟨(n+1)*c, s₀, mul_pos (by positivity) hc, hs₀, ?_⟩
  intro s hs ht
  have h := hb s hs ht
  rw [comm_ham, ← ho_defect_eq_word H0 D Uk hH0 hD s] at h
  calc
    _ ≤ n * ‖hoDefect H0 D Uk s‖ := infinity_norm_le_dimension_mul_l2 _
    _ ≤ (n+1)*‖hoDefect H0 D Uk s‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    _ ≤ (n+1)*(c*s^2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = ((n+1)*c)*s^2 := (mul_assoc _ _ _).symm

end Qatlib.Papers.GroundDBrak24.MainResults
