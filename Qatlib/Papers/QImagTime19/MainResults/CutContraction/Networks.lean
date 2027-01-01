/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.CutContraction.Frontier

@[expose] public section

/-!
# Assembling and contracting local factors

A site carries one initial and final record factor. Every occurrence of
a filter contributes a separate weight depending on its own support.
The contractions for Eq. (36) of arXiv:1901.07653v3 use the same site
order for the numerator and normalization.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.CutContraction

open Finset Resource.DenseElimination

variable {N : ℕ} {J : Type} [Fintype J] {S : J → Finset (Fin N)}


variable {D : Fin N → Type} [∀ i, Fintype (D i)] (h : ∀ a, (S a).Nonempty)
  (site : ∀ i, D i → Run ℂ) (gate : J → Assignment D → Run ℂ)

/-- Introduce a site and all filters whose first site it is. Every
complex multiplication of a filter weight costs six real operations. -/
def factor : Factors D := fun i x =>
  let incoming := arrivals h i
  ⟨(site i (x i)).value * ∏ j ∈ incoming, (gate j x).value,
    (site i (x i)).work + ∑ j ∈ incoming, ((gate j x).work + 6)⟩

/-- The evaluation order for local filters preserves every factor in the
global sum. Factors do not have to commute as quantum operators. -/
theorem factor_partition :
    partition (factor h site gate) = ∑ x : Assignment D,
      (∏ i, (site i (x i)).value) * ∏ j, (gate j x).value := by
  unfold partition
  refine sum_congr rfl fun x _ => ?_
  simp only [factor, prod_mul_distrib, arrivals, prod_fiberwise]

omit [∀ i, Fintype (D i)] in
/-- The support law for the local matrix entries gives precisely the
dependency restriction of the elimination algorithm. -/
theorem factor_local
    (hl : ∀ a x y, (∀ i ∈ S a, x i = y i) → (gate a x).value = (gate a y).value) :
    Local (cuts S) (factor h site gate) := by
  intro i x y hi hf
  simp only [factor, hi]
  congr 1
  refine prod_congr rfl fun a ha => hl a x y fun j hj => ?_
  by_cases he : j = i
  · subst j
    exact hi
  exact hf j (available h ha hj he)

omit [∀ i, Fintype (D i)] in
/-- Arithmetic of one factor with at most r incoming filters. -/
theorem factor_work {r u v : ℕ} (hr : Load S r)
    (hu : ∀ i a, (site i a).work ≤ u) (hv : ∀ j x, (gate j x).work ≤ v)
    (i : Fin N) (x : Assignment D) :
    (factor h site gate i x).work ≤ u + r * (v+6) := by
  refine Nat.add_le_add (hu i _) ?_
  refine (sum_le_sum fun j _ => Nat.add_le_add_right (hv j x) 6).trans ?_
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (arrivals_le h hr i)

/-- The actual shared-table algorithm for a site and filter network. -/
def network (z : Assignment D) : Run ℂ := contract (cuts S) (factor h site gate) z

/-- A single network evaluation computes the sum of all history weights
within its stated real arithmetic budget. -/
theorem network_spec (z : Assignment D) {B w r u v : ℕ}
    (hB : 1 ≤ B) (hd : ∀ i, Fintype.card (D i) ≤ B)
    (hw : Width S w) (hr : Load S r)
    (hu : ∀ i a, (site i a).work ≤ u) (hv : ∀ j x, (gate j x).work ≤ v)
    (hl : ∀ a x y, (∀ i ∈ S a, x i = y i) → (gate a x).value = (gate a y).value) :
    (network h site gate z).value = ∑ x : Assignment D,
      (∏ i, (site i (x i)).value) * ∏ j, (gate j x).value ∧
    (network h site gate z).work ≤ work N B w (u + r * (v+6)) := by
  have hc := contract_spec (factor_local h site gate hl) hB hd hw
    (factor_work h site gate hr hu hv) z
  exact ⟨hc.1.trans (factor_partition h site gate), hc.2⟩

end Qatlib.Papers.QImagTime19.MainResults.CutContraction
