/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic

/-!
# Coefficient rows of the modified Macaulay matrix

Rows are degree-truncated monomial multiples of the input polynomials. The
nonconstant columns and the right-hand side separate the coefficients of the
constant term as in [ChenGaoBoolean2017], Definition 3.1. The box indices allow the
paper's power-of-two padding. Lemma 3.8 and Corollary 3.9 give the decomposition and
support bound, and the evaluation-vector inclusion is the forward direction of
Lemma 3.18. The converse and the quantum cost model require additional results.
See [arXiv:1712.06239v3](https://arxiv.org/abs/1712.06239v3).
-/

@[expose] public section

namespace Qatlib.Papers.BoolEquation17.MainResults.MacaulayCoefficients

open Classical MvPolynomial
open scoped BigOperators

variable {r n R C : ℕ}

/-- Exponents in a coordinate box with side length `B`. -/
abbrev ExponentBox (n B : ℕ) := Fin n → Fin B

/-- Interpret a box index as a finitely supported exponent. -/
def exponent {B : ℕ} (u : ExponentBox n B) : Fin n →₀ ℕ where
  support := Finset.univ.filter fun i => (u i : ℕ) ≠ 0
  toFun i := (u i : ℕ)
  mem_support_toFun i := by simp

/-- The total degree of a finitely supported exponent. -/
def degree (u : Fin n →₀ ℕ) : ℕ := ∑ i, u i

/-- Nonconstant monomials in the column box. -/
abbrev Column (n C : ℕ) := {v : ExponentBox n C // exponent v ≠ 0}

/-- The row polynomial is the monomial multiple when its degree fits the cutoff,
and zero in the padded rows. -/
noncomputable def rowPolynomial (F : Fin r → MvPolynomial (Fin n) ℂ) (D : ℕ)
    (u : Fin r × ExponentBox n R) : MvPolynomial (Fin n) ℂ :=
  if degree (exponent u.2) + (F u.1).totalDegree ≤ D then
    monomial (exponent u.2) 1 * F u.1 else 0

/-- The modified Macaulay matrix contains the nonconstant coefficients of each row. -/
noncomputable def coefficientMatrix (F : Fin r → MvPolynomial (Fin n) ℂ) (D : ℕ) :
    Matrix (Fin r × ExponentBox n R) (Column n C) ℂ :=
  fun u v => (rowPolynomial F D u).coeff (exponent v.1)

/-- Moving the constant coefficient to the right-hand side negates it. -/
noncomputable def rightHandSide (F : Fin r → MvPolynomial (Fin n) ℂ) (D : ℕ)
    (u : Fin r × ExponentBox n R) : ℂ :=
  -(rowPolynomial F D u).coeff 0

/-- The unweighted matrix for one monomial of one input polynomial, with the same
degree cutoff and omitted constant column as the coefficient matrix. -/
noncomputable def monomialPart (F : Fin r → MvPolynomial (Fin n) ℂ) (D : ℕ)
    (i : Fin r) (a : Fin n →₀ ℕ) :
    Matrix (Fin r × ExponentBox n R) (Column n C) ℂ :=
  fun u v => if u.1 = i ∧ degree (exponent u.2) + (F i).totalDegree ≤ D ∧
    exponent u.2 + a = exponent v.1 then 1 else 0

/-- Box indices that encode the same exponent agree coordinatewise. -/
private theorem exponent_injective {B : ℕ} : Function.Injective (@exponent n B) := by
  intro u v h
  funext i
  exact Fin.ext (congrArg (fun w : Fin n →₀ ℕ => w i) h)

/-- The coefficient matrix is the coefficient-weighted sum of its binary monomial
parts, with at most one nonzero in each row and column of each part. -/
theorem coefficient_matrix_decomposition (F : Fin r → MvPolynomial (Fin n) ℂ) (D : ℕ) :
    (coefficientMatrix F D : Matrix (Fin r × ExponentBox n R) (Column n C) ℂ) =
      ∑ i, ∑ a ∈ (F i).support, (F i).coeff a • monomialPart F D i a ∧
    ∀ (i : Fin r) (a : Fin n →₀ ℕ),
      (∀ u v w, (monomialPart F D i a : Matrix (Fin r × ExponentBox n R) (Column n C) ℂ)
          u v ≠ 0 → monomialPart F D i a u w ≠ 0 → v = w) ∧
      (∀ u w v, (monomialPart F D i a : Matrix (Fin r × ExponentBox n R) (Column n C) ℂ)
          u v ≠ 0 → monomialPart F D i a w v ≠ 0 → u = w) := by
  classical
  constructor
  · apply Matrix.ext
    intro u v
    rw [Matrix.sum_apply, Finset.sum_eq_single u.1]
    · rw [Matrix.sum_apply]
      by_cases h : degree (exponent u.2) + (F u.1).totalDegree ≤ D
      · simp only [coefficientMatrix, rowPolynomial, ite_eq_left h]
        conv_lhs => rw [← support_sum_monomial_coeff (F u.1), Finset.mul_sum]
        simp only [coeff_sum, monomial_mul_monomial, one_mul, coeff_monomial, Matrix.smul_apply,
          smul_eq_mul, monomialPart, true_and, and_iff_right h]
        apply Finset.sum_congr rfl
        intro a _
        split_ifs <;> simp_all
      · simp [coefficientMatrix, rowPolynomial, monomialPart, h]
    · intro i _ hi
      simp [Matrix.sum_apply, monomialPart, Ne.symm hi]
    · simp
  · intro i a
    have nonzero {u : Fin r × ExponentBox n R} {v : Column n C}
        (h : monomialPart F D i a u v ≠ 0) :
        u.1 = i ∧ exponent u.2 + a = exponent v.1 := by
      by_cases hp : u.1 = i ∧ degree (exponent u.2) +
          (F i).totalDegree ≤ D ∧ exponent u.2 + a = exponent v.1
      · exact ⟨hp.1, hp.2.2⟩
      · exact (h (ite_eq_right hp)).elim
    constructor
    · intro u v w hv hw
      exact Subtype.ext (exponent_injective ((nonzero hv).2.symm.trans (nonzero hw).2))
    · intro u w v hu hw
      obtain ⟨hui, hue⟩ := nonzero hu
      obtain ⟨hwi, hwe⟩ := nonzero hw
      exact Prod.ext (hui.trans hwi.symm)
        (exponent_injective (add_right_cancel (hue.trans hwe.symm)))

/-- If each summand has at most one nonzero entry, the number of nonzero entries in
their sum is bounded by the number of summands. -/
private theorem card_nonzero_sum_le {ι α : Type*} [Fintype ι] [Fintype α]
    (f : ι → α → ℂ)
    (hf : ∀ i a b, f i a ≠ 0 → f i b ≠ 0 → a = b) :
    ((Finset.univ : Finset α).filter (fun a => (∑ i, f i a) ≠ 0)).card ≤
      Fintype.card ι := by
  classical
  let support := fun i => (Finset.univ : Finset α).filter (fun a => f i a ≠ 0)
  calc
    _ ≤ (Finset.univ.biUnion support).card := by
      apply Finset.card_le_card
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp only [support, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra! hz
      exact ha (Finset.sum_eq_zero fun i _ => hz i)
    _ ≤ ∑ i, (support i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : ι, 1 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.card_le_one.mpr
      intro a ha b hb
      exact hf i a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    _ = Fintype.card ι := by simp

/-- Every row and column has at most the total number of monomials in the input system. -/
theorem coefficient_matrix_sparse (F : Fin r → MvPolynomial (Fin n) ℂ) (D : ℕ) :
    let A : Matrix (Fin r × ExponentBox n R) (Column n C) ℂ := coefficientMatrix F D
    let T := ∑ i, (F i).support.card
    (∀ u, (Finset.univ.filter fun v => A u v ≠ 0).card ≤ T) ∧
      ∀ v, (Finset.univ.filter fun u => A u v ≠ 0).card ≤ T := by
  classical
  obtain ⟨hsum, hsparse⟩ := coefficient_matrix_decomposition (R := R) (C := C) F D
  let Part := Σ i : Fin r, ↥(F i).support
  let entry (t : Part) (u : Fin r × ExponentBox n R) (v : Column n C) :=
    (F t.1).coeff t.2 * monomialPart F D t.1 t.2 u v
  have hentry (u : Fin r × ExponentBox n R) (v : Column n C) :
      coefficientMatrix F D u v = ∑ t : Part, entry t u v := by
    rw [hsum, Matrix.sum_apply, Fintype.sum_sigma]
    simp [Part, entry, Matrix.sum_apply, Matrix.smul_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact (Finset.sum_attach (F i).support
      (fun a => (F i).coeff a * monomialPart F D i a u v)).symm
  have hcard : Fintype.card Part = ∑ i, (F i).support.card := by simp [Part]
  dsimp only
  simp_rw [hentry, ← hcard]
  constructor
  · intro u
    apply card_nonzero_sum_le
    intro t v w hv hw
    exact (hsparse t.1 t.2).1 u v w (right_ne_zero_of_mul hv) (right_ne_zero_of_mul hw)
  · intro v
    apply card_nonzero_sum_le
    intro t u w hu hw
    exact (hsparse t.1 t.2).2 u w v (right_ne_zero_of_mul hu) (right_ne_zero_of_mul hw)

/-- Every Macaulay row polynomial has total degree at most the cutoff. -/
private theorem row_total_degree_le (F : Fin r → MvPolynomial (Fin n) ℂ) (D : ℕ)
    (u : Fin r × ExponentBox n R) : (rowPolynomial F D u).totalDegree ≤ D := by
  classical
  unfold rowPolynomial
  split_ifs with h
  · refine (totalDegree_mul _ _).trans ((Nat.add_le_add_right (totalDegree_monomial_le _ _) _).trans ?_)
    simpa [degree, Finsupp.sum_fintype] using h
  · simp

/-- Expanding a bounded-degree polynomial over the nonconstant monomial box
recovers its evaluation after subtracting its constant coefficient. -/
private theorem sum_nonconstant_coefficients
    (p : MvPolynomial (Fin n) ℂ) (hp : p.totalDegree < C) (x : Fin n → ℂ) :
    (∑ v : Column n C, p.coeff (exponent v.1) * (exponent v.1).prod (fun i e => x i ^ e)) =
      eval x p - p.coeff 0 := by
  classical
  let term (a : Fin n →₀ ℕ) := p.coeff a * a.prod (fun i e => x i ^ e)
  have hsum : eval x p = ∑ a ∈ p.support, term a := by
    calc
      eval x p = eval x (∑ a ∈ p.support, monomial a (p.coeff a)) :=
        congrArg (eval x) p.as_sum
      _ = ∑ a ∈ p.support, term a := by
        rw [map_sum]
        exact Finset.sum_congr rfl (fun _ _ => eval_monomial)
  have hconst : (∑ a ∈ p.support.filter (fun a => a = 0), term a) = p.coeff 0 := by
    rw [Finset.filter_eq']
    by_cases h : (0 : Fin n →₀ ℕ) ∈ p.support
    · rw [ite_eq_left h, Finset.sum_singleton]
      simp [term]
    · have hz : p.coeff 0 = 0 := by simpa [mem_support_iff] using h
      rw [ite_eq_right h, Finset.sum_empty, hz]
  have hsplit := Finset.sum_filter_add_sum_filter_not p.support (fun a => a ≠ 0) term
  simp only [not_not, hconst, ← hsum] at hsplit
  rw [← hsplit, add_sub_cancel_right]
  symm
  let column (a : Fin n →₀ ℕ) (ha : a ∈ p.support.filter (fun a => a ≠ 0)) :
      Column n C :=
    ⟨fun i => ⟨a i, by
      have hdeg : degree a ≤ p.totalDegree := by
        simpa [degree, Finsupp.sum_fintype] using le_totalDegree (Finset.mem_filter.mp ha).1
      exact (Finset.single_le_sum (fun (j : Fin n) _ => Nat.zero_le (a j))
        (Finset.mem_univ i)).trans_lt (hdeg.trans_lt hp)⟩,
      by
        intro h
        apply (Finset.mem_filter.mp ha).2
        ext i
        have hi := congrArg (fun e : Fin n →₀ ℕ => e i) h
        exact hi⟩
  have hexp (a : Fin n →₀ ℕ) (ha : a ∈ p.support.filter (fun a => a ≠ 0)) :
      exponent (column a ha).1 = a := by
    ext i
    rfl
  change (∑ a ∈ p.support.filter (fun a => a ≠ 0), term a) =
    ∑ v : Column n C, term (exponent v.1)
  refine Finset.sum_bij_ne_zero (fun a ha _ => column a ha)
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a ha _ b hb _ hab
    simpa only [hexp] using congrArg (fun v : Column n C => exponent v.1) hab
  · intro v _ hv
    have hmem : exponent v.1 ∈ p.support.filter (fun a => a ≠ 0) :=
      Finset.mem_filter.mpr ⟨mem_support_iff.mpr (left_ne_zero_of_mul hv), v.2⟩
    exact ⟨exponent v.1, hmem, hv, Subtype.ext (exponent_injective (hexp _ hmem))⟩
  · intro a ha _
    rw [hexp a ha]

/-- Every affine combination of evaluation vectors at common zeros solves the
modified Macaulay system when the column box contains all degrees up to the cutoff. -/
theorem affine_evaluations_solve {w : Type*} [Fintype w]
    (F : Fin r → MvPolynomial (Fin n) ℂ) (D : ℕ) (hC : D < C)
    (x : w → Fin n → ℂ) (hx : ∀ j i, eval (x j) (F i) = 0)
    (η : w → ℂ) (hη : ∑ j, η j = 1) :
    (coefficientMatrix F D : Matrix (Fin r × ExponentBox n R) (Column n C) ℂ).mulVec
        (fun v => ∑ j, η j * (exponent v.1).prod (fun i e => x j i ^ e)) =
      rightHandSide F D := by
  funext u
  have heval (j : w) : eval (x j) (rowPolynomial F D u) = 0 := by
    unfold rowPolynomial
    split_ifs <;> simp [hx]
  have hsum (j : w) :
      (∑ v : Column n C, (rowPolynomial F D u).coeff (exponent v.1) *
        (exponent v.1).prod (fun i e => x j i ^ e)) = rightHandSide F D u := by
    rw [sum_nonconstant_coefficients _ ((row_total_degree_le F D u).trans_lt hC),
      heval, zero_sub, rightHandSide]
  simp only [Matrix.mulVec, dotProduct, coefficientMatrix, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm _ (η _), ← Finset.mul_sum, hsum]
  rw [← Finset.sum_mul, hη, one_mul]

end Qatlib.Papers.BoolEquation17.MainResults.MacaulayCoefficients
