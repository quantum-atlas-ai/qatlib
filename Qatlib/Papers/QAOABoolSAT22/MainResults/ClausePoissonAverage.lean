/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABoolSAT22.MainResults.Definitions.SourceDefinitions
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# Clause averages for random k-SAT

For the signed literals of [QAOABoolSAT22], Lemma 5, simultaneous rejection
fixes the sign on each variable where the selected assignments agree.
For Proposition 6, expanding a product of clause factors over subsets of
the path positions gives the expected weight of one clause. Averaging
independent clauses over the Poisson count exponentiates this weight.
The reduction from the QAOA circuit to a sum over such weighted paths
is outside the scope of this module.

[arXiv:2208.06909v1](https://arxiv.org/abs/2208.06909v1)
-/

namespace Qatlib.Papers.QAOABoolSAT22

open Qatlib.Papers.QAOABoolSAT22.MainResults
open scoped BigOperators

set_option autoImplicit false

/-- Number of variables on which every selected pair of assignments agrees. -/
noncomputable def agreementCount {n : ℕ} {ι : Type*} (y : ι → Assignment n)
    (J : Finset ι) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin n ↦ ∀ j ∈ J, ∀ l ∈ J, y j i = y l i).card

/-- The fraction of signed literals rejected by all selected assignments,
with the empty selection contributing probability one. -/
noncomputable def literalRejection {n : ℕ} {ι : Type*} (y : ι → Assignment n)
    (J : Finset ι) : ℝ := by
  classical
  exact if J.Nonempty then (agreementCount y J : ℝ) / (2 * n) else 1

/-- The clause factor used in the path average. A rejected assignment contributes
`1 + u j` and an accepted assignment contributes one. For a phase factor with angle
`θ`, take `u j = exp (I * θ) - 1`. For the measured assignment take `u j = -1`. -/
noncomputable def clausePathWeight {n k : ℕ} {ι : Type*} [Fintype ι]
    (y : ι → Assignment n) (u : ι → ℂ) (σ : Clause n k) : ℂ :=
  ∏ j, (1 + if clauseSat σ (y j) = false then u j else 0)

/-- The subset expansion for one clause. Each monomial is weighted by the
probability of simultaneous rejection at its selected path positions. -/
noncomputable def clausePathMoment {n : ℕ} {ι : Type*} [Fintype ι]
    (k : ℕ) (y : ι → Assignment n) (u : ι → ℂ) : ℂ := by
  classical
  exact ∑ J ∈ (Finset.univ : Finset ι).powerset,
    (∏ j ∈ J, u j) * (literalRejection y J : ℂ) ^ k

/-- A clause is rejected precisely when each of its literals is rejected. -/
private theorem clause_reject_iff {n k : ℕ} (σ : Clause n k) (y : Assignment n) :
    clauseSat σ y = false ↔ ∀ i : Fin k, y (σ i).1 ≠ (σ i).2 := by
  simp [clauseSat, literalSat]

/-- Forgetting the sign gives a bijection from simultaneously rejected literals
to agreement variables once at least one assignment is selected. -/
private noncomputable def rejectedLiteralEquiv {n : ℕ} {ι : Type*}
    (y : ι → Assignment n) (J : Finset ι) (j₀ : ι) (hj₀ : j₀ ∈ J) :
    {l : Lit n // ∀ j ∈ J, y j l.1 ≠ l.2} ≃
      {i : Fin n // ∀ j ∈ J, ∀ l ∈ J, y j i = y l i} where
  toFun l := ⟨l.val.1, fun j hj t ht ↦ by
    have h₁ := l.property j hj
    have h₂ := l.property t ht
    cases hj' : y j l.val.1 <;> cases ht' : y t l.val.1 <;>
      cases hs : l.val.2 <;> simp_all⟩
  invFun i := ⟨(i.val, !y j₀ i.val), fun j hj ↦ by
    rw [i.property j hj j₀ hj₀]
    cases y j₀ i.val <;> simp⟩
  left_inv l := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change (!y j₀ l.val.1) = l.val.2
      have h := l.property j₀ hj₀
      cases h₀ : y j₀ l.val.1 <;> cases hs : l.val.2 <;> simp_all
  right_inv _ := rfl

/-- Lemma 5, equation (27), for independent uniform signed literals.
The empty selection is included, as is the empty clause. -/
theorem uniform_clause_rejection {n k : ℕ} (hn : 0 < n) {ι : Type*}
    (y : ι → Assignment n) (J : Finset ι) :
    ((Finset.univ.filter fun σ : Clause n k ↦ ∀ j ∈ J, clauseSat σ (y j) = false).card : ℝ)
        / (2 * (n : ℝ)) ^ k = literalRejection y J ^ k := by
  classical
  have count :
      (Finset.univ.filter fun σ : Clause n k ↦ ∀ j ∈ J, clauseSat σ (y j) = false).card =
        Fintype.card {l : Lit n // ∀ j ∈ J, y j l.1 ≠ l.2} ^ k := by
    rw [← Fintype.card_subtype]
    let e :
        {σ : Clause n k // ∀ j ∈ J, clauseSat σ (y j) = false} ≃
          (Fin k → {l : Lit n // ∀ j ∈ J, y j l.1 ≠ l.2}) :=
      { toFun := fun σ i ↦ ⟨σ.val i, fun j hj ↦ (clause_reject_iff _ _).mp (σ.property j hj) i⟩
        invFun := fun σ ↦ ⟨(fun i ↦ (σ i).val), fun j hj ↦
          (clause_reject_iff _ _).mpr fun i ↦ (σ i).property j hj⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_pi_const]
  rw [count, Nat.cast_pow, ← div_pow]
  congr 1
  by_cases hJ : J.Nonempty
  · obtain ⟨j₀, hj₀⟩ := hJ
    rw [Fintype.card_congr (rejectedLiteralEquiv y J j₀ hj₀), Fintype.card_subtype]
    simp [literalRejection, agreementCount, show J.Nonempty from ⟨j₀, hj₀⟩]
  · have hempty : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
    subst J
    simp [literalRejection, Fintype.card_subtype, Fintype.card_prod, mul_comm, hn.ne']

/-- The uniform clause average of the product of phase and satisfaction factors
is the subset expansion used in the proof of Proposition 6. -/
theorem uniform_clause_path_moment {n k : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι]
    (y : ι → Assignment n) (u : ι → ℂ) :
    (∑ σ : Clause n k, clausePathWeight y u σ) / (2 * (n : ℂ)) ^ k =
      clausePathMoment k y u := by
  classical
  unfold clausePathWeight clausePathMoment
  simp_rw [Finset.prod_one_add]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  let (σ : Clause n k) : Decidable (∀ j ∈ J, clauseSat σ (y j) = false) :=
    Finset.decidableDforallFinset
  have hprod (σ : Clause n k) :
      (∏ j ∈ J, if clauseSat σ (y j) = false then u j else 0) =
        if ∀ j ∈ J, clauseSat σ (y j) = false then ∏ j ∈ J, u j else 0 := by
    by_cases h : ∀ j ∈ J, clauseSat σ (y j) = false
    · rw [ite_eq_left h]
      exact Finset.prod_congr rfl fun j hj ↦ ite_eq_left (h j hj)
    · obtain ⟨j, hj, hsat⟩ := not_forall₂.mp h
      rw [ite_eq_right h]
      exact Finset.prod_eq_zero hj (ite_eq_right hsat)
  simp_rw [hprod]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, mul_div_assoc]
  congr 1
  simpa only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_ofNat] using
    congrArg Complex.ofReal (uniform_clause_rejection (k := k) hn y J)

/-- The Poisson average of products of clause path factors is a single exponential
of the subset interactions. The sum uses the actual signed clause tuples and the
Poisson weights of Definition 1. For Proposition 6 this is the average at fixed
path assignments, prior to multiplying by mixer entries and summing over paths. -/
theorem poisson_clause_path_moment {n k : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι]
    (r : ℝ) (y : ι → Assignment n) (u : ι → ℂ) :
    (∑' m : ℕ, (poissonWeight r n m : ℂ) *
        ((2 * (n : ℂ)) ^ (k * m))⁻¹ *
        ∑ σ : Fin m → Clause n k, ∏ c : Fin m, clausePathWeight y u (σ c)) =
      Complex.exp ((r : ℂ) * n * (clausePathMoment k y u - 1)) := by
  classical
  calc
    _ = ∑' m : ℕ, Complex.exp (-((r : ℂ) * n)) *
        (((r : ℂ) * n * clausePathMoment k y u) ^ m / (m.factorial : ℂ)) := by
      apply tsum_congr
      intro m
      rw [← Fintype.sum_pow, pow_mul, ← inv_pow, mul_assoc (poissonWeight r n m : ℂ),
        ← mul_pow, ← div_eq_inv_mul, uniform_clause_path_moment hn]
      simp only [poissonWeight, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_neg, Complex.ofReal_natCast, Complex.ofReal_exp, mul_pow]
      ring
    _ = _ := by
      have hseries := congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℂ))
        ((r : ℂ) * n * clausePathMoment k y u)
      rw [tsum_mul_left, ← hseries, ← Complex.exp_eq_exp_ℂ, ← Complex.exp_add]
      congr 1
      ring

end Qatlib.Papers.QAOABoolSAT22
