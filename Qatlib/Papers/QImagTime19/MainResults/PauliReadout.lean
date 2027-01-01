/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.PauliWitness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Fixed two-site Pauli expectations for a real QITE update

The sentence following Eq. (21) of [QImagTime19] compares the number
of generators with the number of Pauli expectations. To recover even
the real symmetric matrix on the six active generators from a fixed
set of local Pauli expectations on arbitrary real four-qubit pure inputs,
exactly nine nontrivial observables are needed. Two sites form the domain
and two are untouched. This concerns exact expectation values, not the
number of measurement settings, shots or the use of extra prior data.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.PauliReadout

open Matrix RealFit LocalSupport PauliWords PauliProducts PauliPairs PauliReduction PauliWitness

/-- A fixed set of expectations suffices if equal readings on any two
allowed states imply equal symmetric matrices on all active indices. -/
def Recovers (S : Finset (Word 2)) : Prop :=
  ∀ ψ φ : State Register, RealState ψ → RealState φ → ‖ψ‖ = 1 → ‖φ‖ = 1 →
    (∀ w ∈ S, value w ψ = value w φ) →
    ∀ u ∈ active 2, ∀ v ∈ active 2, system observable ψ u v = system observable φ u v

private theorem self_adjoint (w : Word 2) : (observable w)ᴴ = observable w := by
  rw [observable, FilterIdentity.exterior, lift_adjoint, (PauliWords.hermitian w).eq]

/-- Each Gram entry is the expectation of the ordered Pauli product
including its complex phase. -/
theorem gram_value (ψ : State Register) {u v w : Word 2} {z : ℂ}
    (hm : op u * op v = z • op w) :
    RealFit.gram observable ψ u v = z * value w ψ := by
  have he : observable u * observable v = z • observable w := by
    simp only [observable, FilterIdentity.exterior, lift_mul, hm]
    ext i j
    simp [lift, mul_ite]
  rw [gram_entry, self_adjoint, he]
  have ha : act (z • observable w) ψ = z • act (observable w) ψ := by
    simp [act, Matrix.smul_mulVec]
  rw [ha, inner_smul_right, value]

/-- Omitting any one of the nine expectations loses an actual entry
of the symmetric Gram matrix on two normalized real purifications. -/
theorem missing {w : Word 2} (hw : w ∈ targets) :
    (∀ b, RealState (input w b) ∧ ‖input w b‖ = 1) ∧
    (∀ q, q ≠ w → value q (input w true) = value q (input w false)) ∧
    ∃ u ∈ active 2, ∃ v ∈ active 2,
      system observable (input w true) u v ≠ system observable (input w false) u v := by
  refine ⟨fun b => ⟨real_input hw b,normalized hw b⟩,?_,?_⟩
  · intro q hq
    simp [readout,hq]
  · obtain ⟨u,hu,v,hv,r,hr,hm⟩ := occurs hw
    refine ⟨u,hu,v,hv,?_⟩
    have hn : w ≠ 0 := fun h => Finset.mem_compl.mp hw (h ▸ Finset.mem_insert_self _ _)
    simp only [system, Matrix.of_apply, gram_value _ hm, readout, ite_eq_right hn, zero_add,
      ↓reduceIte, polarity]
    rcases hr with h|h <;> norm_num [h]

private theorem zero_value {ψ : State Register} (hψ : ‖ψ‖ = 1) :
    value 0 ψ = 1 := by
  rw [value, observable, FilterIdentity.exterior, zero_word, lift_one, act_one,
    inner_self_eq_norm_sq_to_K, hψ]
  norm_num

private theorem odd_value {ψ : State Register} (hψ : RealState ψ)
    {w : Word 2} (hw : w ∈ active 2) : value w ψ = 0 := by
  have he (x y : Register) : star (observable w x y) = -observable w x y := by
    simp only [observable, FilterIdentity.exterior, lift, Matrix.of_apply]
    split
    · simp only [op_star, ite_eq_left hw, neg_one_mul]
    · simp
  have hc : star (value w ψ) = value w ψ := by
    rw [value]
    exact (inner_conj_symm _ _).trans ((FilterIdentity.move _ _ _).trans (by rw [self_adjoint]))
  have hn : star (value w ψ) = -value w ψ := by
    rw [value, EuclideanSpace.inner_eq_star_dotProduct]
    change star (∑ i, (∑ j, observable w i j * amp ψ j) * star (amp ψ i)) =
      -∑ i, (∑ j, observable w i j * amp ψ j) * star (amp ψ i)
    have hp (x) : star (amp ψ x) = amp ψ x := hψ x
    simp only [hp,star_sum,star_mul,he,mul_neg,Finset.sum_neg_distrib]
    simp [mul_comm]
  exact neg_eq_self.mp (hn.symm.trans hc)

/-- Exact recovery in the fixed-expectation model is equivalent to
including all nine real nonidentity words. -/
theorem recovers_iff (S : Finset (Word 2)) : Recovers S ↔ targets ⊆ S := by
  constructor
  · intro hs w hw
    by_contra h
    obtain ⟨hψ,ha,u,hu,v,hv,hne⟩ := missing hw
    exact hne (hs _ _ (hψ true).1 (hψ false).1 (hψ true).2 (hψ false).2
      (fun q hq => ha q fun he => h (he ▸ hq)) u hu v hv)
  · intro hs ψ φ hψ hφ hn hm hv u _ v _
    have hall (w : Word 2) : value w ψ = value w φ := by
      by_cases h₀ : w = 0
      · subst w
        rw [zero_value hn,zero_value hm]
      by_cases hw : w ∈ active 2
      · rw [odd_value hψ hw,odd_value hφ hw]
      exact hv w (hs (by simp [targets,hw,h₀]))
    simp only [system, Matrix.of_apply, gram_value _ (word_mul u v), hall]

/-- Nine expectations suffice. Six, the number of active generators,
cannot suffice under the same information model. -/
theorem nine_required : Recovers targets ∧ targets.card = 9 ∧
    ∀ S, Recovers S → 9 ≤ S.card ∧ (active 2).card < S.card := by
  refine ⟨(recovers_iff _).mpr (Finset.Subset.refl _), nine.2,?_⟩
  intro S hs
  have h := Finset.card_le_card ((recovers_iff _).mp hs)
  rw [nine.2] at h
  exact ⟨h,by rw [nine.1]; omega⟩

end Qatlib.Papers.QImagTime19.MainResults.PauliReadout
