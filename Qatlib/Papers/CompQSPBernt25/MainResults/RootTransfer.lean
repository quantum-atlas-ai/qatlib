/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Math.Analysis.LaurentPolys.BoundaryCanon.DeflatedSchwarzAndFilterComp
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Fintype.BigOperators

/-!
# Exterior root choices for complementary polynomials

The root replacements in Eq. (2.3) of
[Berntson and Sünderhauf, arXiv:2406.04246v2](https://arxiv.org/pdf/2406.04246v2)
preserve the defining unit-circle modulus. A repeated exterior root gives a choice of
multiplicity from zero through the full multiplicity. Roots on the unit circle stay fixed.
-/

@[expose] public section

set_option autoImplicit false

open Polynomial
open scoped BigOperators Classical
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

namespace Qatlib.Papers.CompQSPBernt25.MainResults

/-- The reciprocal conjugate of a complex root. -/
noncomputable def reflectedComplementRoot (r : ℂ) : ℂ := (star r)⁻¹

/-- The distinct roots of the polynomial, without their multiplicity. -/
noncomputable abbrev ComplementRoot (Q : ℂ[X]) := ↥Q.roots.toFinset

/-- The number of choices for how many copies of a root to reflect.
Only roots with modulus strictly greater than one give a choice. -/
noncomputable def rootTransferChoices (Q : ℂ[X]) (r : ComplementRoot Q) : ℕ :=
  if 1 < ‖r.val‖ then Q.rootMultiplicity r.val + 1 else 1

/-- A transfer chooses the number of copies of each repeated exterior root to reflect. -/
noncomputable abbrev ComplementRootTransfers (Q : ℂ[X]) :=
  (r : ComplementRoot Q) → Fin (rootTransferChoices Q r)

/-- The exact linear factor used after clearing the denominator in Eq. (2.3). -/
noncomputable def transferLinearFactor (r : ℂ) : ℂ[X] :=
  C (-star r) * (X - C (reflectedComplementRoot r))

/-- The product of all retained and transferred copies of one root. -/
noncomputable def rootTransferFactor (Q : ℂ[X]) (k : ComplementRootTransfers Q)
    (r : ComplementRoot Q) : ℂ[X] :=
  (X - C r.val) ^ (Q.rootMultiplicity r.val - (k r).val) *
    transferLinearFactor r.val ^ (k r).val

/-- The polynomial built from the actual root allocation in Eq. (2.3). -/
noncomputable def complementWithRootTransfers (Q : ℂ[X]) (k : ComplementRootTransfers Q) : ℂ[X] :=
  C Q.leadingCoeff * ∏ r : ComplementRoot Q, rootTransferFactor Q k r

/-- A transfer never uses more than the available multiplicity. -/
private theorem root_transfer_le (Q : ℂ[X]) (k : ComplementRootTransfers Q)
    (r : ComplementRoot Q) : (k r).val ≤ Q.rootMultiplicity r.val := by
  have h := (k r).isLt
  change (k r).val < rootTransferChoices Q r at h
  unfold rootTransferChoices at h
  split at h <;> omega

/-- A root on or inside the unit circle is never transferred by an exterior allocation. -/
private theorem root_transfer_zero (Q : ℂ[X]) (k : ComplementRootTransfers Q)
    (r : ComplementRoot Q) (hr : ¬1 < ‖r.val‖) : (k r).val = 0 := by
  have ht : (k r).val < rootTransferChoices Q r := (k r).isLt
  have he : rootTransferChoices Q r = 1 := by simp only [rootTransferChoices, ite_eq_right hr]
  exact Nat.lt_one_iff.mp (ht.trans_eq he)

/-- A positive number of transfers requires an exterior root. -/
private theorem root_transfer_exterior (Q : ℂ[X]) (k : ComplementRootTransfers Q)
    (r : ComplementRoot Q) (h : (k r).val ≠ 0) : 1 < ‖r.val‖ :=
  Classical.byContradiction (fun hr => h (root_transfer_zero Q k r hr))

/-- A reciprocal conjugate preserves the split into inside and outside with the
inequality reversed. -/
private theorem reflected_exterior_inside (r : ℂ) (hr : 1 < ‖r‖) :
    ‖reflectedComplementRoot r‖ < 1 := by
  rw [reflectedComplementRoot, norm_inv, norm_star, inv_lt_one₀ (by positivity)]
  exact hr

/-- The reciprocal conjugation map is injective. -/
private theorem reflected_complement_root_injective : Function.Injective reflectedComplementRoot :=
  inv_injective.comp star_injective

/-- The literal reflected factor evaluates to the numerator printed in Eq. (2.3). -/
private theorem eval_transfer_linear {r : ℂ} (hr : r ≠ 0) (z : ℂ) :
    (transferLinearFactor r).eval z = 1 - star r * z := by
  have h : star r ≠ 0 := by simpa using hr
  simp only [transferLinearFactor, reflectedComplementRoot, eval_mul, eval_C, eval_sub, eval_X]
  rw [neg_mul, mul_sub, mul_inv_cancel₀ h]
  ring

/-- The two linear factors have equal modulus on a positively normalized unit circle. -/
private theorem norm_transferred_linear {r z : ℂ} (hr : r ≠ 0) (hz : ‖z‖ = 1) :
    ‖(transferLinearFactor r).eval z‖ = ‖z-r‖ := by
  rw [eval_transfer_linear hr]
  have hzz : z * star z = 1 := by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  calc
    ‖1 - star r*z‖ = ‖z*star (z-r)‖ := by
      congr 1
      rw [star_sub, mul_sub, hzz]
      ring
    _ = _ := by rw [norm_mul, hz, norm_star, one_mul]

/-- The untransferred root counts recover the split factorization of a complex polynomial. -/
private theorem complement_root_factorization (Q : ℂ[X]) :
    Q = C Q.leadingCoeff * ∏ r : ComplementRoot Q, (X - C r.val) ^ Q.rootMultiplicity r.val := by
  have h := (IsAlgClosed.splits Q).eq_prod_roots
  rw [Finset.prod_multiset_map_count] at h
  rw [Finset.prod_coe_sort (f := fun r : ℂ => (X - C r) ^ Q.rootMultiplicity r)]
  simpa only [Polynomial.count_roots] using h

/-- Each polynomial built by the source transfers has exactly the original unit-circle modulus. -/
theorem complement_root_transfers_circle_norm (Q : ℂ[X]) (k : ComplementRootTransfers Q)
    (z : ℂ) (hz : ‖z‖ = 1) : ‖(complementWithRootTransfers Q k).eval z‖ = ‖Q.eval z‖ := by
  conv_rhs => rw [complement_root_factorization Q]
  simp only [complementWithRootTransfers, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    norm_mul, norm_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro r _
  have hk := root_transfer_le Q k r
  unfold rootTransferFactor
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, norm_mul, norm_pow]
  by_cases h : (k r).val = 0
  · simp [h]
  have hR : r.val ≠ 0 :=
    norm_ne_zero_iff.mp ((zero_lt_one.trans (root_transfer_exterior Q k r h)).ne')
  rw [norm_transferred_linear hR hz, ← pow_add, Nat.sub_add_cancel hk]

/-- Each root block has degree its original multiplicity. All reflected factors with
a positive exponent have nonzero linear coefficient. -/
private theorem root_transfer_factor_degree (Q : ℂ[X]) (k : ComplementRootTransfers Q)
    (r : ComplementRoot Q) :
    (rootTransferFactor Q k r).natDegree = Q.rootMultiplicity r.val ∧ rootTransferFactor Q k r ≠ 0 := by
  have hk := root_transfer_le Q k r
  by_cases h : (k r).val = 0
  · simp [rootTransferFactor, h, X_sub_C_ne_zero]
  have hR : r.val ≠ 0 :=
    norm_ne_zero_iff.mp ((zero_lt_one.trans (root_transfer_exterior Q k r h)).ne')
  have hn : -star r.val ≠ 0 := by simpa using hR
  have hb : transferLinearFactor r.val ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr hn) (X_sub_C_ne_zero _)
  have hd : (transferLinearFactor r.val).natDegree = 1 := by
    rw [transferLinearFactor, natDegree_C_mul hn, natDegree_X_sub_C]
  constructor
  · rw [rootTransferFactor, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ hb),
      natDegree_pow, natDegree_pow, natDegree_X_sub_C, hd, mul_one, mul_one,
      Nat.sub_add_cancel hk]
  · exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ hb)

/-- The actual source transfers preserve degree, hence any existing degree bound. -/
theorem complement_root_transfers_natDegree (Q : ℂ[X]) (hQ : Q ≠ 0)
    (k : ComplementRootTransfers Q) :
    (complementWithRootTransfers Q k).natDegree = Q.natDegree := by
  rw [complementWithRootTransfers, natDegree_C_mul (leadingCoeff_ne_zero.mpr hQ),
    natDegree_prod _ _ (fun r _ => (root_transfer_factor_degree Q k r).2)]
  simp_rw [(root_transfer_factor_degree Q k _).1]
  conv_rhs => rw [complement_root_factorization Q, natDegree_C_mul (leadingCoeff_ne_zero.mpr hQ),
    natDegree_prod _ _ (fun r _ => pow_ne_zero _ (X_sub_C_ne_zero _))]
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one]

/-- Every transfer allocation yields an actual complementary polynomial of the source degree. -/
theorem complement_root_transfers_solution (P Q : ℂ[X]) (d : ℕ) (hc : BoundaryCanonical P Q d)
    (hQ : Q ≠ 0) (k : ComplementRootTransfers Q) :
    (complementWithRootTransfers Q k).natDegree = Q.natDegree ∧
      ∀ z : ℂ, ‖z‖ = 1 →
        ‖P.eval z‖ ^ 2 + ‖(complementWithRootTransfers Q k).eval z‖ ^ 2 = 1 := by
  refine ⟨complement_root_transfers_natDegree Q hQ k, fun z hz => ?_⟩
  rw [complement_root_transfers_circle_norm Q k z hz]
  exact hc.2.1 z hz

/-- Multiplication by a unit complex phase identifies two complementary polynomials. -/
def ComplementPhaseEquivalent (A B : ℂ[X]) : Prop :=
  ∃ c : ℂ, ‖c‖ = 1 ∧ A = C c * B

/-- There are exactly `β+1` transfer choices for each distinct strictly exterior root.
All other roots contribute one choice. -/
theorem card_complement_root_transfers (Q : ℂ[X]) :
    Fintype.card (ComplementRootTransfers Q) =
      ∏ r ∈ Q.roots.toFinset.filter (fun r => 1 < ‖r‖), (Q.rootMultiplicity r + 1) := by
  change Fintype.card ((r : ComplementRoot Q) → Fin (rootTransferChoices Q r)) = _
  rw [Fintype.card_pi]
  rw [Finset.prod_filter, ← Finset.prod_coe_sort
    (f := fun r : ℂ => if 1 < ‖r‖ then Q.rootMultiplicity r + 1 else 1)]
  exact Finset.prod_congr rfl (fun r _ => Fintype.card_fin (rootTransferChoices Q r))

/-- A root block contributes the retained and reflected multiplicities. -/
private theorem root_transfer_factor_multiplicity (Q : ℂ[X]) (k : ComplementRootTransfers Q)
    (r : ComplementRoot Q) (x : ℂ) :
    (rootTransferFactor Q k r).rootMultiplicity x =
        (if x = r.val then Q.rootMultiplicity r.val - (k r).val else 0) +
      (if x = reflectedComplementRoot r.val then (k r).val else 0) := by
  by_cases h : (k r).val = 0
  · rw [rootTransferFactor, h, Nat.sub_zero, pow_zero, mul_one, ← Polynomial.count_roots,
      roots_pow, roots_X_sub_C, Multiset.count_nsmul, Multiset.count_singleton]
    split_ifs <;> simp
  have hR : r.val ≠ 0 :=
    norm_ne_zero_iff.mp ((zero_lt_one.trans (root_transfer_exterior Q k r h)).ne')
  have hc : -star r.val ≠ 0 := by simpa using hR
  rw [← Polynomial.count_roots]
  unfold rootTransferFactor
  rw [roots_mul (root_transfer_factor_degree Q k r).2, Multiset.count_add,
    roots_pow, roots_pow, transferLinearFactor, roots_C_mul _ hc, roots_X_sub_C, roots_X_sub_C]
  simp only [Multiset.count_nsmul, Multiset.count_singleton]
  split_ifs <;> simp

/-- The root multiplicity in a nonzero finite product is the sum of its factor multiplicities. -/
private theorem rootMultiplicity_transfer_prod {ι : Type*} (s : Finset ι) (F : ι → ℂ[X])
    (hF : ∀ i ∈ s, F i ≠ 0) (x : ℂ) :
    (∏ i ∈ s, F i).rootMultiplicity x = ∑ i ∈ s, (F i).rootMultiplicity x := by
  rw [← Polynomial.count_roots, roots_prod _ _ (Finset.prod_ne_zero_iff.2 hF),
    Multiset.count_bind]
  simp only [Polynomial.count_roots]
  rfl

/-- Reading the multiplicity at an interior reciprocal conjugate recovers exactly the
selected transfer count for that exterior root of a canonical complement. -/
theorem complement_root_transfer_recover (P Q : ℂ[X]) (d : ℕ) (hc : BoundaryCanonical P Q d)
    (hQ : Q ≠ 0) (k : ComplementRootTransfers Q) (r : ComplementRoot Q)
    (hr : 1 < ‖r.val‖) :
    (complementWithRootTransfers Q k).rootMultiplicity (reflectedComplementRoot r.val) =
      (k r).val := by
  have ho := (hc.2.2.resolve_left hQ).2.2
  have hi := reflected_exterior_inside r.val hr
  have hret (s : ComplementRoot Q) : s.val ≠ reflectedComplementRoot r.val := by
    intro he
    have h : s.val ∈ Q.roots := Multiset.mem_toFinset.mp s.property
    exact ho _ hi (he ▸ Polynomial.isRoot_of_mem_roots h)
  unfold complementWithRootTransfers
  rw [← Polynomial.count_roots, roots_C_mul _ (leadingCoeff_ne_zero.mpr hQ),
    Polynomial.count_roots, rootMultiplicity_transfer_prod _ _
      (fun s _ => (root_transfer_factor_degree Q k s).2)]
  have hef (s : ComplementRoot Q) :
      reflectedComplementRoot r.val = reflectedComplementRoot s.val ↔ s = r := by
    constructor
    · intro h; exact Subtype.ext (reflected_complement_root_injective h.symm)
    · rintro rfl; rfl
  calc
    _ = ∑ s : ComplementRoot Q, if s = r then (k s).val else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      rw [root_transfer_factor_multiplicity, ite_eq_right (hret s).symm, zero_add]
      simp only [hef s]
    _ = _ := by simp

/-- Distinct source transfer choices give distinct phase classes of actual complements. -/
theorem complement_root_transfer_injective_phase (P Q : ℂ[X]) (d : ℕ)
    (hc : BoundaryCanonical P Q d) (hQ : Q ≠ 0) {k l : ComplementRootTransfers Q}
    (h : ComplementPhaseEquivalent (complementWithRootTransfers Q k) (complementWithRootTransfers Q l)) :
    k = l := by
  obtain ⟨c, hcn, he⟩ := h
  have hcz : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hcn]; norm_num)
  have he' := congrArg Polynomial.roots he
  rw [roots_C_mul _ hcz] at he'
  funext r
  apply Fin.ext
  by_cases hr : 1 < ‖r.val‖
  · have hh := congrArg (Multiset.count (reflectedComplementRoot r.val)) he'
    rw [Polynomial.count_roots, Polynomial.count_roots,
      complement_root_transfer_recover P Q d hc hQ k r hr,
      complement_root_transfer_recover P Q d hc hQ l r hr] at hh
    exact hh
  · exact (root_transfer_zero Q k r hr).trans (root_transfer_zero Q l r hr).symm

/-- Root multiplicities of the allocated polynomial are exactly the sum of the
retained and reflected block counts. -/
theorem complement_root_transfers_multiplicity (Q : ℂ[X]) (hQ : Q ≠ 0)
    (k : ComplementRootTransfers Q) (x : ℂ) :
    (complementWithRootTransfers Q k).rootMultiplicity x =
      ∑ r : ComplementRoot Q,
        ((if x = r.val then Q.rootMultiplicity r.val - (k r).val else 0) +
        (if x = reflectedComplementRoot r.val then (k r).val else 0)) := by
  unfold complementWithRootTransfers
  rw [← Polynomial.count_roots, roots_C_mul _ (leadingCoeff_ne_zero.mpr hQ),
    Polynomial.count_roots, rootMultiplicity_transfer_prod _ _
      (fun s _ => (root_transfer_factor_degree Q k s).2)]
  simp_rw [root_transfer_factor_multiplicity]

/-- Reflecting twice restores the original root. -/
private theorem reflected_complement_root_involutive : Function.Involutive reflectedComplementRoot := by
  intro r
  simp [reflectedComplementRoot, star_inv₀]

/-- Reflecting a nonzero strictly interior root gives a strictly exterior root. -/
private theorem reflected_inner_exterior (r : ℂ) (hr : ‖r‖ < 1) (hr₀ : r ≠ 0) :
    1 < ‖reflectedComplementRoot r‖ := by
  rw [reflectedComplementRoot, norm_inv, norm_star, one_lt_inv₀ (norm_pos_iff.mpr hr₀)]
  exact hr

/-- The root produced by moving each interior root out of the unit disk. -/
private noncomputable def exteriorizedRoot (r : ℂ) : ℂ :=
  if ‖r‖ < 1 then reflectedComplementRoot r else r

/-- The factor used to move a single interior root outward with the same circle modulus. -/
private noncomputable def exteriorizedRootFactor (r : ℂ) : ℂ[X] :=
  C (if ‖r‖ < 1 then -star r else 1) * (X - C (exteriorizedRoot r))

/-- For a nonzero input root the exteriorized factor has degree one and is nonzero. -/
private theorem exteriorized_factor_degree (r : ℂ) (hr : r ≠ 0) :
    (exteriorizedRootFactor r).natDegree = 1 ∧ exteriorizedRootFactor r ≠ 0 := by
  have h : (if ‖r‖ < 1 then -star r else (1 : ℂ)) ≠ 0 := by
    split_ifs <;> simp [hr]
  constructor
  · rw [exteriorizedRootFactor, natDegree_C_mul h, natDegree_X_sub_C]
  · exact mul_ne_zero (C_ne_zero.mpr h) (X_sub_C_ne_zero _)

/-- The exteriorized factor preserves the norm on the unit circle. -/
private theorem exteriorized_factor_norm (r z : ℂ) (hr : r ≠ 0) (hz : ‖z‖ = 1) :
    ‖(exteriorizedRootFactor r).eval z‖ = ‖z-r‖ := by
  by_cases h : ‖r‖ < 1
  · simpa only [exteriorizedRootFactor, exteriorizedRoot, ite_eq_left h, transferLinearFactor]
      using norm_transferred_linear hr hz
  · simp [exteriorizedRootFactor, exteriorizedRoot, h]

/-- Evaluating at zero detects exactly whether zero can occur in the root list. -/
private theorem complement_root_nonzero {S : ℂ[X]} (hS : S.eval 0 ≠ 0) (r : ComplementRoot S) :
    r.val ≠ 0 := by
  intro he
  have h : r.val ∈ S.roots := Multiset.mem_toFinset.mp r.property
  have hh := Polynomial.isRoot_of_mem_roots h
  change S.eval r.val = 0 at hh
  rw [he] at hh
  exact hS hh

/-- The polynomial obtained by reflecting each interior root of a polynomial outward. -/
private noncomputable def exteriorizedComplement (S : ℂ[X]) : ℂ[X] :=
  C S.leadingCoeff * ∏ r : ComplementRoot S, exteriorizedRootFactor r.val ^ S.rootMultiplicity r.val

/-- Exteriorization preserves the degree if the initial polynomial has no root at zero. -/
private theorem exteriorized_complement_degree (S : ℂ[X]) (hS : S.eval 0 ≠ 0) :
    (exteriorizedComplement S).natDegree = S.natDegree := by
  have hn : S ≠ 0 := by intro h; simp [h] at hS
  rw [exteriorizedComplement, natDegree_C_mul (leadingCoeff_ne_zero.mpr hn),
    natDegree_prod _ _ (fun r _ => pow_ne_zero _ (exteriorized_factor_degree _ (complement_root_nonzero hS r)).2)]
  simp_rw [natDegree_pow, fun r : ComplementRoot S =>
    (exteriorized_factor_degree r.val (complement_root_nonzero hS r)).1, mul_one]
  conv_rhs =>
    rw [complement_root_factorization S, natDegree_C_mul (leadingCoeff_ne_zero.mpr hn),
      natDegree_prod _ _ (fun r _ => pow_ne_zero _ (X_sub_C_ne_zero _))]
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one]

/-- Exteriorization preserves the original unit-circle modulus. -/
private theorem exteriorized_complement_norm (S : ℂ[X]) (hS : S.eval 0 ≠ 0) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(exteriorizedComplement S).eval z‖ = ‖S.eval z‖ := by
  conv_rhs => rw [complement_root_factorization S]
  simp only [exteriorizedComplement, eval_mul, eval_C, eval_prod, norm_mul, norm_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro r _
  simp only [eval_pow, norm_pow, exteriorized_factor_norm r.val z (complement_root_nonzero hS r) hz,
    eval_sub, eval_X, eval_C]

/-- The exteriorized polynomial has no open-disk root. -/
private theorem exteriorized_complement_no_interior (S : ℂ[X]) (hS : S.eval 0 ≠ 0)
    (z : ℂ) (hz : ‖z‖ < 1) : (exteriorizedComplement S).eval z ≠ 0 := by
  have hn : S ≠ 0 := by intro h; simp [h] at hS
  rw [exteriorizedComplement, eval_mul, eval_C, eval_prod]
  refine mul_ne_zero (leadingCoeff_ne_zero.mpr hn) (Finset.prod_ne_zero_iff.2 fun r _ => ?_)
  rw [eval_pow]
  apply pow_ne_zero
  rw [exteriorizedRootFactor, eval_mul, eval_C, eval_sub, eval_X, eval_C]
  have hr := complement_root_nonzero hS r
  have h1 : 1 ≤ ‖exteriorizedRoot r.val‖ := by
    by_cases h : ‖r.val‖ < 1
    · rw [exteriorizedRoot, ite_eq_left h]
      exact (reflected_inner_exterior _ h hr).le
    · rw [exteriorizedRoot, ite_eq_right h]
      exact le_of_not_gt h
  refine mul_ne_zero ?_ (sub_ne_zero.mpr fun he => (not_le_of_gt hz) (he.symm ▸ h1))
  split_ifs <;> simp [hr]

/-- Multiplicities of the exteriorized polynomial sum the initial root counts
with the same exteriorized value. -/
private theorem exteriorized_complement_multiplicity (S : ℂ[X]) (hS : S.eval 0 ≠ 0) (x : ℂ) :
    (exteriorizedComplement S).rootMultiplicity x =
      ∑ r : ComplementRoot S, if x = exteriorizedRoot r.val then S.rootMultiplicity r.val else 0 := by
  have hn : S ≠ 0 := by intro h; simp [h] at hS
  unfold exteriorizedComplement
  rw [← Polynomial.count_roots, roots_C_mul _ (leadingCoeff_ne_zero.mpr hn), Polynomial.count_roots]
  rw [rootMultiplicity_transfer_prod _ _
    (fun r _ => pow_ne_zero _ (exteriorized_factor_degree _ (complement_root_nonzero hS r)).2)]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Polynomial.count_roots, roots_pow, exteriorizedRootFactor, roots_C_mul,
    roots_X_sub_C, Multiset.count_nsmul, Multiset.count_singleton]
  · split_ifs <;> simp
  · have hr := complement_root_nonzero hS r
    split_ifs <;> simp [hr]

/-- Exteriorizing an arbitrary complement and fixing its phase recovers the
canonical complement, so the exteriorized polynomial has exactly its roots. -/
private theorem exteriorized_complement_roots (P Q S : ℂ[X]) (d : ℕ)
    (hc : BoundaryCanonical P Q d) (hSd : S.natDegree ≤ d) (hS₀ : S.eval 0 ≠ 0)
    (hS : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖^2 + ‖S.eval z‖^2 = 1) :
    (exteriorizedComplement S).roots = Q.roots := by
  let B := exteriorizedComplement S
  have hb : B.eval 0 ≠ 0 := exteriorized_complement_no_interior S hS₀ 0 (by simp)
  let c : ℂ := (‖B.eval 0‖ : ℂ) / B.eval 0
  have hcn : ‖c‖ = 1 := by
    change ‖(‖B.eval 0‖ : ℂ) / B.eval 0‖ = 1
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hb)]
  have hcz : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hcn]; norm_num)
  have hnorm : (C c * B).eval 0 = (‖B.eval 0‖ : ℂ) := by
    rw [eval_mul, eval_C]
    exact div_mul_cancel₀ _ hb
  have hBC : BoundaryCanonical P (C c * B) d := by
    refine ⟨?_, ?_, Or.inr ⟨?_, ?_, ?_⟩⟩
    · rw [natDegree_C_mul hcz, exteriorized_complement_degree S hS₀]
      exact hSd
    · intro z hz
      rw [eval_mul, eval_C, norm_mul, hcn, one_mul, exteriorized_complement_norm S hS₀ z hz]
      exact hS z hz
    · rw [hnorm, Complex.ofReal_re]
      exact norm_pos_iff.mpr hb
    · rw [hnorm, Complex.ofReal_im]
    · intro z hz
      rw [eval_mul, eval_C]
      exact mul_ne_zero hcz (exteriorized_complement_no_interior S hS₀ z hz)
  have he := congrArg Polynomial.roots (boundaryCanonical_unique P Q (C c * B) d hc hBC)
  rwa [roots_C_mul _ hcz] at he

/-- Every root of a polynomial with `p(0) ≠ 0` is nonzero, and a label outside
the root set has zero multiplicity. -/
private theorem multiplicity_eq_zero_not_mem (S : ℂ[X]) {x : ℂ} (hx : x ∉ S.roots.toFinset) :
    S.rootMultiplicity x = 0 := by
  rw [← Polynomial.count_roots]
  exact Multiset.count_eq_zero_of_notMem (fun h => hx (Multiset.mem_toFinset.mpr h))

/-- Summing a single root indicator returns that root's multiplicity, including
the zero count for a point outside the finite root set. -/
private theorem sum_complement_root_multiplicity (S : ℂ[X]) (x : ℂ) :
    (∑ r : ComplementRoot S, if x = r.val then S.rootMultiplicity r.val else 0) =
      S.rootMultiplicity x := by
  rw [Finset.sum_coe_sort (f := fun r : ℂ => if x = r then S.rootMultiplicity r else 0),
    Finset.sum_ite_eq]
  by_cases h : x ∈ S.roots.toFinset
  · simp [h]
  · simp [h, multiplicity_eq_zero_not_mem S h]

/-- A strictly exterior value is produced only by the corresponding pair of
reciprocal-conjugate original roots. -/
private theorem exteriorized_eq_pair (x r : ℂ) (hx : 1 < ‖x‖) :
    x = exteriorizedRoot r ↔ x = r ∨ reflectedComplementRoot x = r := by
  by_cases ha : ‖r‖ < 1
  · have hne : x ≠ r := fun h => (not_lt_of_ge hx.le) (h.symm ▸ ha)
    rw [exteriorizedRoot, ite_eq_left ha, or_iff_right hne]
    constructor
    · intro h
      rw [h, reflected_complement_root_involutive]
    · intro h
      rw [← h, reflected_complement_root_involutive]
  · have hne : reflectedComplementRoot x ≠ r :=
      fun h => ha (h ▸ reflected_exterior_inside x hx)
    rw [exteriorizedRoot, ite_eq_right ha, or_iff_left hne]

/-- A unit-circle root keeps its original location under exteriorization. -/
private theorem exteriorized_eq_boundary (x r : ℂ) (hx : ‖x‖ = 1) (hr : r ≠ 0) :
    x = exteriorizedRoot r ↔ x = r := by
  by_cases ha : ‖r‖ < 1
  · have hwide := reflected_inner_exterior r ha hr
    have hne : x ≠ reflectedComplementRoot r := by
      intro h
      rw [← h, hx] at hwide
      exact lt_irrefl _ hwide
    have hn : x ≠ r := by intro h; rw [← h, hx] at ha; exact lt_irrefl _ ha
    simp [exteriorizedRoot, ha, hne, hn]
  · rw [exteriorizedRoot, ite_eq_right ha]

/-- A canonical exterior multiplicity is the total of the two corresponding
multiplicities for any complementary polynomial with nonzero constant term. -/
theorem complement_exterior_pair_multiplicity (P Q S : ℂ[X]) (d : ℕ)
    (hc : BoundaryCanonical P Q d) (hSd : S.natDegree ≤ d) (hS₀ : S.eval 0 ≠ 0)
    (hS : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖^2 + ‖S.eval z‖^2 = 1)
    (x : ℂ) (hx : 1 < ‖x‖) :
    Q.rootMultiplicity x = S.rootMultiplicity x + S.rootMultiplicity (reflectedComplementRoot x) := by
  have hr := exteriorized_complement_roots P Q S d hc hSd hS₀ hS
  have he : Q.rootMultiplicity x = (exteriorizedComplement S).rootMultiplicity x := by
    rw [← Polynomial.count_roots, ← Polynomial.count_roots, hr]
  rw [he, exteriorized_complement_multiplicity S hS₀ x]
  have hne : x ≠ reflectedComplementRoot x := by
    intro h
    have ht := reflected_exterior_inside x hx
    rw [← h] at ht
    exact (not_lt_of_ge hx.le) ht
  have ht (r : ComplementRoot S) :
      (if x = exteriorizedRoot r.val then S.rootMultiplicity r.val else 0) =
      (if x = r.val then S.rootMultiplicity r.val else 0) +
      (if reflectedComplementRoot x = r.val then S.rootMultiplicity r.val else 0) := by
    simp_rw [exteriorized_eq_pair x r.val hx]
    by_cases h : x = r.val
    · have hn : reflectedComplementRoot x ≠ r.val := fun h' => hne (h.trans h'.symm)
      rw [ite_eq_left (Or.inl h), ite_eq_left h, ite_eq_right hn, add_zero]
    · simp [h]
  simp_rw [ht]
  rw [Finset.sum_add_distrib, sum_complement_root_multiplicity, sum_complement_root_multiplicity]

/-- Multiplicities on the circle are unchanged among exact complementary polynomials. -/
theorem complement_boundary_root_multiplicity (P Q S : ℂ[X]) (d : ℕ)
    (hc : BoundaryCanonical P Q d) (hSd : S.natDegree ≤ d) (hS₀ : S.eval 0 ≠ 0)
    (hS : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖^2 + ‖S.eval z‖^2 = 1)
    (x : ℂ) (hx : ‖x‖ = 1) : Q.rootMultiplicity x = S.rootMultiplicity x := by
  have hr := exteriorized_complement_roots P Q S d hc hSd hS₀ hS
  have he : Q.rootMultiplicity x = (exteriorizedComplement S).rootMultiplicity x := by
    rw [← Polynomial.count_roots, ← Polynomial.count_roots, hr]
  rw [he, exteriorized_complement_multiplicity S hS₀ x]
  have hb (r : ComplementRoot S) : x = exteriorizedRoot r.val ↔ x = r.val :=
    exteriorized_eq_boundary x r.val hx (complement_root_nonzero hS₀ r)
  simp_rw [hb]
  exact sum_complement_root_multiplicity S x

/-- For a quantity on the finite root labels, summing the indicator of a single
given complex number returns its value on that label, if present. -/
private theorem root_label_sum (Q : ℂ[X]) (f : ComplementRoot Q → ℕ) (x : ℂ) :
    (∑ r : ComplementRoot Q, if x = r.val then f r else 0) =
      if hx : x ∈ Q.roots.toFinset then f ⟨x,hx⟩ else 0 := by
  by_cases hx : x ∈ Q.roots.toFinset
  · rw [dite_eq_left hx]
    let a : ComplementRoot Q := ⟨x,hx⟩
    have h (r : ComplementRoot Q) : x = r.val ↔ r = a := by
      constructor
      · intro he; exact Subtype.ext he.symm
      · intro he; exact congrArg Subtype.val he.symm
    simp_rw [h]
    simp [a]
  · rw [dite_eq_right hx]
    exact Finset.sum_eq_zero fun r _ => ite_eq_right (fun h : x = r.val => hx (h.symm ▸ r.property))

/-- Away from the open disk, only retained copies contribute to the root count. -/
private theorem root_transfer_outer_count (Q : ℂ[X]) (hQ : Q ≠ 0)
    (k : ComplementRootTransfers Q) (x : ℂ) (hx : 1 ≤ ‖x‖) :
    (complementWithRootTransfers Q k).rootMultiplicity x =
      if hm : x ∈ Q.roots.toFinset then Q.rootMultiplicity x - (k ⟨x,hm⟩).val else 0 := by
  rw [complement_root_transfers_multiplicity Q hQ k]
  have hh (r : ComplementRoot Q) :
      (if x = reflectedComplementRoot r.val then (k r).val else 0) = 0 := by
    by_cases h : (k r).val = 0
    · simp [h]
    · apply ite_eq_right
      intro he
      have hl := reflected_exterior_inside _ (root_transfer_exterior Q k r h)
      rw [← he] at hl
      exact (not_lt_of_ge hx) hl
  simp_rw [hh, add_zero]
  exact root_label_sum Q (fun r => Q.rootMultiplicity r.val - (k r).val) x

/-- In the open disk, only the corresponding transferred exterior copies
can contribute to the root count. -/
private theorem root_transfer_inner_count (P Q : ℂ[X]) (d : ℕ) (hc : BoundaryCanonical P Q d)
    (hQ : Q ≠ 0) (k : ComplementRootTransfers Q) (x : ℂ) (hx : ‖x‖ < 1) :
    (complementWithRootTransfers Q k).rootMultiplicity x =
      if hm : reflectedComplementRoot x ∈ Q.roots.toFinset
        then (k ⟨reflectedComplementRoot x,hm⟩).val else 0 := by
  rw [complement_root_transfers_multiplicity Q hQ k]
  have hret (r : ComplementRoot Q) :
      (if x = r.val then Q.rootMultiplicity r.val - (k r).val else 0) = 0 := by
    apply ite_eq_right
    intro he
    have ho := (hc.2.2.resolve_left hQ).2.2 x hx
    rw [he] at ho
    exact ho (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp r.property))
  have href (r : ComplementRoot Q) :
      x = reflectedComplementRoot r.val ↔ reflectedComplementRoot x = r.val := by
    constructor
    · intro h; rw [h, reflected_complement_root_involutive]
    · intro h; rw [← h, reflected_complement_root_involutive]
  simp_rw [hret, zero_add, href]
  exact root_label_sum Q (fun r => (k r).val) (reflectedComplementRoot x)

/-- Equal roots and equal unit-circle norm determine a nonzero complex polynomial
up to one constant of unit modulus. -/
private theorem phase_equiv_of_roots_and_modulus (A B : ℂ[X]) (hB : B ≠ 0)
    (hr : A.roots = B.roots) (hn : ∀ z : ℂ, ‖z‖ = 1 → ‖A.eval z‖ = ‖B.eval z‖) :
    ComplementPhaseEquivalent A B := by
  let F : ℂ[X] := (A.roots.map (X - C ·)).prod
  have hFF : F ≠ 0 := (monic_multisetProd_X_sub_C A.roots).ne_zero
  have ha : A = C A.leadingCoeff * F := (IsAlgClosed.splits A).eq_prod_roots
  have hb : B = C B.leadingCoeff * F := by
    rw [show F = (B.roots.map (X - C ·)).prod by simp only [F, hr]]
    exact (IsAlgClosed.splits B).eq_prod_roots
  have hlc : ‖A.leadingCoeff‖ = ‖B.leadingCoeff‖ := by
    by_contra hc
    apply hFF
    apply polynomial_eq_zero_of_circle_norm_zero
    intro z hz
    have he := hn z hz
    have he' : ‖A.leadingCoeff‖ * ‖F.eval z‖ = ‖B.leadingCoeff‖ * ‖F.eval z‖ := by
      nth_rw 1 [ha] at he
      nth_rw 1 [hb] at he
      simpa only [eval_mul, eval_C, norm_mul] using he
    by_contra hF
    exact hc (mul_right_cancel₀ hF he')
  let c := A.leadingCoeff / B.leadingCoeff
  have hblc : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hB
  have hcn : ‖c‖ = 1 := by
    change ‖A.leadingCoeff / B.leadingCoeff‖ = 1
    rw [norm_div, hlc, div_self (norm_ne_zero_iff.mpr hblc)]
  refine ⟨c, hcn, ?_⟩
  calc
    A = C A.leadingCoeff * F := ha
    _ = C c * (C B.leadingCoeff * F) := by
      rw [← mul_assoc, ← C_mul, show c * B.leadingCoeff = A.leadingCoeff from div_mul_cancel₀ _ hblc]
    _ = C c * B := congrArg (C c * ·) hb.symm

/-- Phase equivalence is symmetric. -/
theorem ComplementPhaseEquivalent.symm {A B : ℂ[X]} (h : ComplementPhaseEquivalent A B) :
    ComplementPhaseEquivalent B A := by
  obtain ⟨c,hc,he⟩ := h
  have hcz : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; norm_num)
  refine ⟨c⁻¹, by rw [norm_inv, hc, inv_one], ?_⟩
  rw [he, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hcz, C_1, one_mul]

/-- Phase equivalence is transitive. -/
theorem ComplementPhaseEquivalent.trans {A B D : ℂ[X]}
    (h : ComplementPhaseEquivalent A B) (h' : ComplementPhaseEquivalent B D) :
    ComplementPhaseEquivalent A D := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨b,hb,he'⟩ := h'
  refine ⟨a*b, by rw [norm_mul, ha, hb, one_mul], ?_⟩
  rw [he, he', ← mul_assoc, C_mul]

/-- Every complementary polynomial with nonzero constant term arises from a unique
source transfer allocation, modulo a unit complex phase. The theorem uses the
actual canonical polynomial and permits repeated and unit-circle roots. -/
theorem complement_root_transfer_choice_unique (P Q S : ℂ[X]) (d : ℕ)
    (hc : BoundaryCanonical P Q d) (hQ : Q ≠ 0) (hSd : S.natDegree ≤ d)
    (hS₀ : S.eval 0 ≠ 0) (hS : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖^2 + ‖S.eval z‖^2 = 1) :
    ∃! k : ComplementRootTransfers Q,
      ComplementPhaseEquivalent S (complementWithRootTransfers Q k) := by
  let k (r : ComplementRoot Q) : Fin (rootTransferChoices Q r) :=
    ⟨if 1 < ‖r.val‖ then S.rootMultiplicity (reflectedComplementRoot r.val) else 0, by
      unfold rootTransferChoices
      split_ifs with h
      · have he := complement_exterior_pair_multiplicity P Q S d hc hSd hS₀ hS r.val h
        omega
      · decide⟩
  have hk (r : ComplementRoot Q) (h : 1 < ‖r.val‖) :
      (k r).val = S.rootMultiplicity (reflectedComplementRoot r.val) := by
    simp only [k, ite_eq_left h]
  let B := complementWithRootTransfers Q k
  have hB : B ≠ 0 := mul_ne_zero (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hQ))
    (Finset.prod_ne_zero_iff.2 fun r _ => (root_transfer_factor_degree Q k r).2)
  have hm (x : ℂ) : B.rootMultiplicity x = S.rootMultiplicity x := by
    rcases lt_trichotomy ‖x‖ 1 with hx | hx | hx
    · rw [root_transfer_inner_count P Q d hc hQ k x hx]
      by_cases hz : x = 0
      · subst x
        have hQ₀ : Q.eval 0 ≠ 0 := (hc.2.2.resolve_left hQ).2.2 0 (by simp)
        have hroot : (0 : ℂ) ∉ Q.roots.toFinset := by
          intro h
          exact hQ₀ (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp h))
        have href : reflectedComplementRoot (0 : ℂ) = 0 := by
          rw [reflectedComplementRoot, star_zero, inv_zero]
        simp only [href, dite_eq_right hroot, Polynomial.rootMultiplicity_eq_zero hS₀]
      · have houter := reflected_inner_exterior x hx hz
        have hpair := complement_exterior_pair_multiplicity P Q S d hc hSd hS₀ hS
          (reflectedComplementRoot x) houter
        rw [reflected_complement_root_involutive] at hpair
        by_cases hmem : reflectedComplementRoot x ∈ Q.roots.toFinset
        · rw [dite_eq_left hmem, hk ⟨_,hmem⟩ houter, reflected_complement_root_involutive]
        · rw [dite_eq_right hmem]
          have hzero := multiplicity_eq_zero_not_mem Q hmem
          omega
    · rw [root_transfer_outer_count Q hQ k x hx.ge]
      have he := complement_boundary_root_multiplicity P Q S d hc hSd hS₀ hS x hx
      by_cases hmem : x ∈ Q.roots.toFinset
      · have hnot : ¬1 < ‖(⟨x,hmem⟩ : ComplementRoot Q).val‖ := by
          change ¬1 < ‖x‖
          rw [hx]
          exact lt_irrefl _
        rw [dite_eq_left hmem, root_transfer_zero Q k ⟨x,hmem⟩ hnot, Nat.sub_zero]
        exact he
      · rw [dite_eq_right hmem, ← he, multiplicity_eq_zero_not_mem Q hmem]
    · rw [root_transfer_outer_count Q hQ k x hx.le]
      have hp := complement_exterior_pair_multiplicity P Q S d hc hSd hS₀ hS x hx
      by_cases hmem : x ∈ Q.roots.toFinset
      · rw [dite_eq_left hmem, hk ⟨x,hmem⟩ hx]
        change Q.rootMultiplicity x - S.rootMultiplicity (reflectedComplementRoot x) =
          S.rootMultiplicity x
        omega
      · rw [dite_eq_right hmem]
        have hz := multiplicity_eq_zero_not_mem Q hmem
        omega
  have hrs : S.roots = B.roots := Multiset.ext.mpr fun x => by
    rw [Polynomial.count_roots, Polynomial.count_roots, hm]
  have hnorm (z : ℂ) (hz : ‖z‖ = 1) : ‖S.eval z‖ = ‖B.eval z‖ := by
    rw [complement_root_transfers_circle_norm Q k z hz]
    nlinarith [hS z hz, hc.2.1 z hz, norm_nonneg (S.eval z), norm_nonneg (Q.eval z)]
  have hphase := phase_equiv_of_roots_and_modulus S B hB hrs hnorm
  refine ⟨k, hphase, fun l hl => ?_⟩
  exact complement_root_transfer_injective_phase P Q d hc hQ (hl.symm.trans hphase)

end Qatlib.Papers.CompQSPBernt25.MainResults
