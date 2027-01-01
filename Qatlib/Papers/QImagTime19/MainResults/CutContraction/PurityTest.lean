/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.Purity
public import Qatlib.Papers.QImagTime19.MainResults.FilterIdentity

@[expose] public section

/-!
# A scalar test for the exceptional qubits

The local data procedure for arXiv:1901.07653v3, Eqs. (37)–(38),
must decide which qubits to include in the joint table without reading
a global state. A trace-one qubit needs only its purity and a threshold
comparison, including the case of equality.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.CutContraction

open Matrix FinalSupport LocalFilter
open scoped Matrix.Norms.L2Operator ComplexConjugate ComplexOrder

private theorem spectral_ceiling {M : Matrix Bool Bool ℂ} (h : M.IsHermitian)
    (v : State Bool) (hv : ‖v‖ = 1) {a : ℝ} (ha : ∀ i, h.eigenvalues i ≤ a) :
    (inner ℂ v (act M v)).re ≤ a := by
  let B := h.eigenvectorBasis
  have he (i : Bool) : act M (B i) = (h.eigenvalues i : ℂ) • B i := by
    apply (EuclideanSpace.equiv Bool ℂ).injective
    change M *ᵥ (h.eigenvectorBasis i).ofLp = _
    rw [h.mulVec_eigenvectorBasis]
    rfl
  have eq (i : Bool) :
      (inner ℂ v (B i) * inner ℂ (B i) (act M v)).re =
      h.eigenvalues i * ‖inner ℂ (B i) v‖ ^ 2 := by
    have hm := FilterIdentity.move M (B i) v
    rw [h.eq, he, inner_smul_left] at hm
    rw [← hm, ← inner_conj_symm v (B i), mul_left_comm]
    rw [← Complex.normSq_eq_conj_mul_self]
    simp [Complex.sq_norm]
  rw [← B.sum_inner_mul_inner v (act M v), Complex.re_sum]
  calc
    _ = ∑ i, h.eigenvalues i * ‖inner ℂ (B i) v‖ ^ 2 := Finset.sum_congr rfl fun i _ => eq i
    _ ≤ ∑ i, a * ‖inner ℂ (B i) v‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha i) (sq_nonneg _)
    _ = a := by rw [← Finset.mul_sum, B.sum_sq_norm_inner_right v, hv, one_pow, mul_one]

private theorem two_numbers {x y t : ℝ} (he : x+y = 1) :
    (t ≤ x ∨ t ≤ y) ↔ t ≤ 1/2 ∨ t^2 + (1-t)^2 ≤ x^2 + y^2 := by
  constructor
  · intro h
    by_cases ht : t ≤ 1/2
    · exact Or.inl ht
    right
    rcases h with hx | hy
    · rw [show y = 1-x by linarith]
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x+t-1 by linarith)]
    rw [show x = 1-y by linarith]
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ y+t-1 by linarith)]
  intro h
  by_contra! hh
  rcases h with ht | hs
  · linarith
  nlinarith [mul_pos (sub_pos.mpr hh.1) (sub_pos.mpr hh.2), congrArg (fun z => z^2) he,
    congrArg (fun z => t*z) he]

/-- The scalar inequality deciding which sites are already nearly pure.
The input M is the two-by-two block reconstructed from its Pauli table. -/
def passes (η : ℝ) (M : Matrix Bool Bool ℂ) : Prop :=
  1 - η ≤ 1/2 ∨ (1 - η)^2 + η^2 ≤ Purity.mass M

/-- A singleton meets the vector-state criterion exactly when the
finite arithmetic purity test passes. -/
theorem passes_iff {N : ℕ} {ψ : State (Bits N)} (hψ : ‖ψ‖ = 1)
    (i : Fin N) (η : ℝ) : passes η (qubit ψ i) ↔ PureEnough η ψ i := by
  obtain ⟨hp,ht⟩ := Purity.site hψ i
  let h := hp.isHermitian
  have he : ∑ i, h.eigenvalues i = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one]
    exact h.trace_eq_sum_eigenvalues.symm.trans ht
  rw [Fintype.sum_bool] at he
  rw [passes, Purity.spectral h, Fintype.sum_bool]
  have hx := two_numbers (t := 1-η) he
  rw [show 1 - (1 - η) = η by ring] at hx
  rw [← hx]
  constructor
  · intro ht
    have hv : ∃ j, 1 - η ≤ h.eigenvalues j := by
      rcases ht with ht | ht
      · exact ⟨true, ht⟩
      exact ⟨false, ht⟩
    obtain ⟨j, hj⟩ := hv
    obtain ⟨v,hv,he⟩ := Purity.eigen_test h j
    exact ⟨v,hv,hj.trans_eq he.symm⟩
  rintro ⟨v,hv,hb⟩
  have hu := hb.trans (spectral_ceiling h v hv
    (a := max (h.eigenvalues true) (h.eigenvalues false)) (by
      intro b
      cases b
      · exact le_max_right _ _
      exact le_max_left _ _))
  exact le_max_iff.mp hu

end Qatlib.Papers.QImagTime19.MainResults.CutContraction
