/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.PhysicalGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two trial states of Theorem 1

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}


/-- Evaluate the form at the actual normalized ground vector. -/
theorem ground_form (c : Bits n → ℝ) (s : ℝ) :
    qform (field c s) (ground (field_hermitian c s)) = bottom c s := by
  rw [qform_of_eigenvector _ _ _ (ground_eq _),ground_unit,mul_one]
  rfl

/-- Localized trial at any coordinate of a real Hamiltonian. -/
theorem entry_upper {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {H : Matrix V V ℝ} (h : H.IsHermitian) (x : V) : low h ≤ H x x := by
  have e := trial h (Pi.single x 1)
  rw [qform,single_dotProduct,Pi.single_eq_same,single_dotProduct,one_mul,
    mulVec_single_one,Matrix.col_apply,one_mul,mul_one] at e
  exact e

/-- The uniform trial gives inequality (5). -/
theorem trial_uniform (π : Equiv.Perm (Bits n)) (s : ℝ) : energy π s ≤ s*n/2 := by
  have h := trial (field_hermitian (cost π) s) (fun _ => 1)
  change energy π s * (∑ _x : Bits n, (1:ℝ)*1) ≤ qform (model π s) (fun _ => 1) at h
  rw [flat_quotient, one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at h
  exact le_of_mul_le_mul_right h (by positivity)

/-- The trial at the image of the zero word. -/
theorem trial_minimum (π : Equiv.Perm (Bits n)) (s : ℝ) :
    energy π s ≤ (1-s)/2*n :=
  (entry_upper (field_hermitian (cost π) s) (π (origin n))).trans_eq (target_entry π s)

/-- The limiting energy density of Theorem 1. -/
def tent (s : ℝ) := min (s/2) ((1-s)/2)

/-- Exact finite upper bound, simultaneously on the entire interval. -/
theorem upper_energy (π : Equiv.Perm (Bits n)) (hn : 0 < n) (s : ℝ) :
    energy π s/n ≤ tent s := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  apply le_min
  · apply (div_le_iff₀ hp).mpr
    linarith [trial_uniform π s]
  · exact (div_le_iff₀ hp).mpr (trial_minimum π s)

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
