/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Moments.Condition
public import Qatlib.Papers.QAOABddOcc14.MainResults.Signs.Pair
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Recover the linear coefficient without an independence assumption
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Expansion

open scoped BigOperators Nat

variable {n k D : ℕ}

open Readout Moments Incidence
variable {p q : Triple n} {A : E3Instance n}

/-- Different ordered triples have zero parity correlation on a uniform input. -/
theorem orthogonal (A : E3Instance n) (h : p ≠ q) :
    (𝔼 x, term A p x * term A q x) = 0 := by
  have hn : ¬p.sites ⊆ q.sites := fun he => h (Triple.sites_injective
    (Finset.eq_of_subset_of_card_le he (by rw [p.sites_card,q.sites_card])))
  obtain ⟨i,hi,hj⟩ := Finset.not_subset.mp hn
  have hp (x : Basis n) : spin p (toggle i x) = -spin p x := by
    rw [spin_product,spin_product]
    change chi p.sites (toggle i x) = -chi p.sites x
    rw [chi_extract hi,chi_extract hi,toggle_sign,chi_toggle (Finset.notMem_erase _ _),neg_mul]
  have hq (x : Basis n) : spin q (toggle i x) = spin q x := by
    simp only [spin_product]
    exact chi_toggle hj x
  have he := Signs.pair_mean (toggle i) (fun x => term A p x * term A q x)
    (fun _ => 0) 0 (fun x => by simp [term,hp,hq])
  simpa only [zero_mul] using he

/-- After cancellation of the other parities, the unit contribution
of the central sign is the only term left. -/
theorem first_moment (hp : p ∈ presentTriples A) :
    (𝔼 x, term A p x * changeAt A p x) = 1 := by
  have hu (x : Basis n) : term A p x * term A p x = 1 := by
    rcases term_cases hp x with h|h <;> simp [h]
  simp_rw [change_split hp,mul_add,hu,Finset.mul_sum]
  rw [Finset.expect_add_distrib,Fintype.expect_const,Finset.expect_sum_comm]
  exact add_eq_left.mpr (Finset.sum_eq_zero fun q hq =>
    orthogonal A (fun e => self_notMem _ _ (e.symm ▸ hq)))

end Qatlib.Papers.QAOABddOcc14.MainResults.Expansion
