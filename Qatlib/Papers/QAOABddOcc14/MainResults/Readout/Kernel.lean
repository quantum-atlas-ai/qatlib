/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Readout.Bit

@[expose] public section

/-!
# Collapse the two computational-basis sums to a single triple flip
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Readout

variable {n : ℕ}

open Real (pi)

/-- The active measurement tags multiply to the clause sign. -/
theorem tag_product (p : Triple n) (z : Basis n) :
    ∏ i, tag (i ∈ p.sites) (z i) = (E3Instance.clauseSign z p : ℂ) := by
  have h : ∀ i, tag (i ∈ p.sites) (z i) =
      if i ∈ p.sites then (bitSign z i : ℂ) else 1 := by
    intro i
    simp [tag,bitSign]
  simp_rw [h]
  rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,p.product]
  simp only [E3Instance.clauseSign, Int.cast_mul]

/-- Three active factors of −i give +i. The diagonal sign is taken
on the left input of the two mixer columns. -/
theorem phase_product (p : Triple n) (x : Basis n) :
    ∏ i, (if i ∈ p.sites then -Complex.I * tag (i ∈ p.sites) (x i) else 1) =
      Complex.I * (E3Instance.clauseSign x p : ℂ) := by
  have h : ∀ i, (if i ∈ p.sites then -Complex.I * tag (i ∈ p.sites) (x i) else 1) =
      (if i ∈ p.sites then -Complex.I else 1) * tag (i ∈ p.sites) (x i) := by
    intro i
    by_cases hi : i ∈ p.sites <;> simp [hi,tag]
  simp_rw [h]
  rw [Finset.prod_mul_distrib,tag_product,← Finset.prod_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.prod_const,p.sites_card]
  rw [pow_succ,neg_sq,Complex.I_sq]
  ring

/-- The contraction with the physical mixer vanishes except on the
unique off-diagonal partner obtained by flipping the marked sites. -/
theorem kernel (p : Triple n) (x y : Basis n) :
    (∑ z : Basis n, (E3Instance.clauseSign z p : ℂ) *
       ((starRingEnd ℂ) (mixAmp (pi/4) z x) * mixAmp (pi/4) z y)) =
    (Complex.I * (E3Instance.clauseSign x p : ℂ)) *
      (if flip p.sites x = y then 1 else 0) := by
  let f (i : Fin n) (b : Bool) :=
    tag (i ∈ p.sites) b * ((starRingEnd ℂ) (bitMixer (pi/4) b (x i)) *
      bitMixer (pi/4) b (y i))
  have ht : ∀ z : Basis n, (E3Instance.clauseSign z p : ℂ) *
      ((starRingEnd ℂ) (mixAmp (pi/4) z x) * mixAmp (pi/4) z y) =
      ∏ i, f i (z i) := by
    intro z
    simp only [f, Finset.prod_mul_distrib, tag_product, ← map_prod, bitMixer, mixAmp]
  simp_rw [ht]
  rw [← Fintype.prod_sum f]
  simp only [f, bit, Finset.prod_mul_distrib]
  rw [phase_product, Fintype.prod_boole]
  simp only [← funext_iff]
  rfl

end Qatlib.Papers.QAOABddOcc14.MainResults.Readout
