/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.CompQSPBernt25.MainResults.ExteriorSchwarz
public import Qatlib.Papers.CompQSPBernt25.MainResults.RootTransfer

/-!
# Phase classes of degree-matched complementary polynomials

The nonzero constant coefficient in Eq. (1.3), together with positive degree,
forces any degree-bounded complement to have nonzero constant coefficient and
full degree. Remark 3 of §1.2 and Eq. (2.3) of §2.1 then count the phase classes
by the independent choices of each strictly exterior root multiplicity in
[Berntson and Sünderhauf, arXiv:2406.04246v2](https://arxiv.org/pdf/2406.04246v2).
-/

@[expose] public section

set_option autoImplicit false

open Polynomial
open scoped BigOperators Classical
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

namespace Qatlib.Papers.CompQSPBernt25.MainResults

/-- Eq. (1.3) excludes the saturation and degree-drop cases: every exact
degree-bounded complement has full degree and nonzero constant term. -/
theorem source_completion_full_degree_and_nonzero_constant {P Q : ℂ[X]} {d : ℕ}
    (hp : P.natDegree = d) (hd : 0 < d) (hp₀ : P.coeff 0 ≠ 0) (hq : Q.natDegree ≤ d)
    (hunit : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 + ‖Q.eval z‖ ^ 2 = 1) :
    Q.natDegree = d ∧ Q.eval 0 ≠ 0 := by
  have hP : P ≠ 0 := fun hpz => hp₀ (by simp [hpz])
  have hpTop : P.coeff d ≠ 0 := by
    rw [← hp]
    exact leadingCoeff_ne_zero.mpr hP
  have he := congrArg (fun A : ℂ[X] => A.coeff 0)
    (circle_completion_reflect_identity hp.le hq hunit)
  simp only [coeff_X_pow, ite_eq_right (Nat.ne_of_lt hd), coeff_add, mul_coeff_zero,
    coeff_reflect, revAt_zero, coeff_map, starRingEnd_apply] at he
  have hpstar : star (P.coeff d) ≠ 0 := by simpa using hpTop
  have hProd : Q.coeff 0 * star (Q.coeff d) ≠ 0 := by
    intro hzero
    rw [hzero, add_zero] at he
    exact (mul_ne_zero hp₀ hpstar) he.symm
  have hqTop : Q.coeff d ≠ 0 := by
    intro hzero
    exact hProd (by simp [hzero])
  have hqzero : Q.coeff 0 ≠ 0 := by
    intro hzero
    exact hProd (by simp [hzero])
  refine ⟨le_antisymm hq (le_of_not_gt fun h => hqTop (coeff_eq_zero_of_natDegree_lt h)), ?_⟩
  simpa only [coeff_zero_eq_eval_zero] using hqzero

/-- The solutions of Problem 1 have degree exactly the prescribed degree. -/
def SourceComplementSolution (P : ℂ[X]) (d : ℕ) :=
  {Q : ℂ[X] // Q.natDegree = d ∧
    ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖^2 + ‖Q.eval z‖^2 = 1}

/-- Phase equivalence on the concrete solution set of Problem 1. -/
def sourceComplementPhaseSetoid (P : ℂ[X]) (d : ℕ) :
    Setoid (SourceComplementSolution P d) where
  r A B := ComplementPhaseEquivalent A.val B.val
  iseqv := ⟨fun A => ⟨1, norm_one, by rw [C_1, one_mul]⟩,
    fun h => ComplementPhaseEquivalent.symm h,
    fun h h' => ComplementPhaseEquivalent.trans h h'⟩

/-- The class of exact degree-matched complementary polynomials modulo unit phase. -/
def SourceComplementPhaseClass (P : ℂ[X]) (d : ℕ) :=
  Quotient (sourceComplementPhaseSetoid P d)

/-- The source root transfers classify every actual complementary polynomial
up to a scalar of unit modulus under the hypotheses of Eq. (1.3). -/
noncomputable def sourceComplementPhaseEquiv (P Q : ℂ[X]) (d : ℕ)
    (hp : P.natDegree = d) (hd : 0 < d) (hp₀ : P.coeff 0 ≠ 0)
    (hc : BoundaryCanonical P Q d) :
    ComplementRootTransfers Q ≃ SourceComplementPhaseClass P d := by
  obtain ⟨hQd, hQ₀⟩ := source_completion_full_degree_and_nonzero_constant hp hd hp₀ hc.1 hc.2.1
  have hQ : Q ≠ 0 := by intro h; simp [h] at hQ₀
  let F (k : ComplementRootTransfers Q) : SourceComplementSolution P d :=
    ⟨complementWithRootTransfers Q k,
      (complement_root_transfers_solution P Q d hc hQ k).1.trans hQd,
      (complement_root_transfers_solution P Q d hc hQ k).2⟩
  let N (k : ComplementRootTransfers Q) : SourceComplementPhaseClass P d :=
    Quotient.mk (sourceComplementPhaseSetoid P d) (F k)
  refine Equiv.ofBijective N ⟨?_, ?_⟩
  · intro k l h
    have he : (sourceComplementPhaseSetoid P d).r (F k) (F l) := Quotient.exact h
    exact complement_root_transfer_injective_phase P Q d hc hQ he
  · intro x
    induction x using Quotient.inductionOn with
    | h S =>
      have hS₀ := (source_completion_full_degree_and_nonzero_constant
        hp hd hp₀ S.property.1.le S.property.2).2
      obtain ⟨k, hk, _⟩ := complement_root_transfer_choice_unique P Q S.val d hc hQ
        S.property.1.le hS₀ S.property.2
      exact ⟨k, Quotient.sound hk.symm⟩

/-- Remark 3's product counts exactly the phase classes in Problem 1. The
product ranges over distinct roots of the canonical complement strictly outside
the closed unit disk, with each root's full polynomial multiplicity. -/
theorem card_source_complement_phase_classes (P Q : ℂ[X]) (d : ℕ)
    (hp : P.natDegree = d) (hd : 0 < d) (hp₀ : P.coeff 0 ≠ 0)
    (hc : BoundaryCanonical P Q d) :
    Nat.card (SourceComplementPhaseClass P d) =
      ∏ r ∈ Q.roots.toFinset.filter (fun r => 1 < ‖r‖), (Q.rootMultiplicity r + 1) := by
  rw [← Nat.card_congr (sourceComplementPhaseEquiv P Q d hp hd hp₀ hc),
    Nat.card_eq_fintype_card, card_complement_root_transfers]

/-- A polynomial and its conjugate reflection have the same
modulus at each point of the unit circle. -/
private theorem conjugate_reflection_circle_norm (Q : ℂ[X]) (d : ℕ)
    (hq : Q.natDegree ≤ d) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(reflect d (Q.map (starRingEnd ℂ))).eval z‖ = ‖Q.eval z‖ := by
  have hzn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have hzstar : star z = z⁻¹ := by
    apply mul_right_cancel₀ hzn
    rw [inv_mul_cancel₀ hzn]
    change (starRingEnd ℂ) z * z = 1
    rw [Complex.conj_mul', hz]
    norm_num
  let := invertibleOfNonzero (inv_ne_zero hzn)
  have hdeg : (Q.map (starRingEnd ℂ)).natDegree ≤ d := by
    rwa [Polynomial.natDegree_map_eq_of_injective star_injective]
  have he := eval₂_reflect_mul_pow (RingHom.id ℂ) z⁻¹ d (Q.map (starRingEnd ℂ)) hdeg
  simp only [invOf_eq_inv, inv_inv, Polynomial.eval₂_id] at he
  have hMap := Polynomial.eval_map_apply (p := Q) (starRingEnd ℂ) z
  change (Q.map (starRingEnd ℂ)).eval (star z) = star (Q.eval z) at hMap
  rw [hzstar] at hMap
  rw [hMap] at he
  simpa only [norm_mul, norm_pow, norm_inv, hz, inv_one, one_pow, mul_one, norm_star]
    using congrArg norm he

/-- In §2.1 the even multiplicity is that of the Laurent gap, not that of the
complement. Clearing its denominator by `z^d` preserves the multiplicity at a
unit-circle point and gives the polynomial on the left-hand side. -/
theorem source_gap_circle_multiplicity {P Q : ℂ[X]} {d : ℕ}
    (hp : P.natDegree = d) (hd : 0 < d) (hp₀ : P.coeff 0 ≠ 0)
    (hc : BoundaryCanonical P Q d) (z : ℂ) (hz : ‖z‖ = 1) :
    ((X^d : ℂ[X]) - P * reflect d (P.map (starRingEnd ℂ))).rootMultiplicity z =
      2 * Q.rootMultiplicity z := by
  have hQ₀ := (source_completion_full_degree_and_nonzero_constant hp hd hp₀ hc.1 hc.2.1).2
  have hQ : Q ≠ 0 := by intro h; simp [h] at hQ₀
  let R := reflect d (Q.map (starRingEnd ℂ))
  have hnorm (t : ℂ) (ht : ‖t‖ = 1) : ‖R.eval t‖ = ‖Q.eval t‖ :=
    conjugate_reflection_circle_norm Q d hc.1 t ht
  have hR : R ≠ 0 := by
    intro h
    apply hQ
    apply polynomial_eq_zero_of_circle_norm_zero
    intro t ht
    simpa only [h, eval_zero, norm_zero] using (hnorm t ht).symm
  have hmult : R.rootMultiplicity z = Q.rootMultiplicity z :=
    le_antisymm (polynomial_circle_modulus_rootMultiplicity_le R Q hR hQ hnorm z hz)
      (polynomial_circle_modulus_rootMultiplicity_le Q R hQ hR
        (fun t ht => (hnorm t ht).symm) z hz)
  have he : (X^d : ℂ[X]) - P * reflect d (P.map (starRingEnd ℂ)) = Q * R := by
    have hid := circle_completion_reflect_identity hp.le hc.1 hc.2.1
    change (X^d : ℂ[X]) = P * reflect d (P.map (starRingEnd ℂ)) + Q * R at hid
    rw [hid, add_sub_cancel_left]
  rw [he, rootMultiplicity_mul (mul_ne_zero hQ hR), hmult]
  omega

end Qatlib.Papers.CompQSPBernt25.MainResults
