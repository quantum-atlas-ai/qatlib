/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.RowQuotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The zero-coordinate trial of equation (12)

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {V : Type} [Fintype V] [DecidableEq V] {H A B : Matrix V V ℝ}
variable {x y u v z : V → ℝ} {E F G a b c d t s : ℝ}


/-- Disconnect one site from a real matrix. -/
def removed (H : Matrix V V ℝ) (i : V) : Matrix V V ℝ :=
  Matrix.of fun j k => if j = i ∨ k = i then 0 else H j k

omit [Fintype V] in
/-- Deleting a row and column retains stoquasticity. -/
theorem removed_sign (h : IsStoquastic H) (i : V) : IsStoquastic (removed H i) := by
  constructor
  · intro j k
    simp only [removed,of_apply,h.1 j k,or_comm]
  · intro j k hj
    simp only [removed,of_apply]
    split
    · exact le_rfl
    · exact h.2 _ _ hj

/-- Away from the selected site the deleted action agrees with the original
action on a vector whose selected component vanishes. -/
theorem removed_action (H : Matrix V V ℝ) {i j : V} (hj : j ≠ i)
    (hu : u i = 0) (he : ∀ k, k ≠ i → v k = u k) :
    (removed H i *ᵥ v) j = (H *ᵥ u) j := by
  rw [mulVec_apply_eq_sum,mulVec_apply_eq_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k = i
  · simp [removed,hk,hu]
  simp [removed,hj,hk,he k hk]

/-- All test vectors avoiding the distinguished site have the same energy
in the deleted matrix. -/
theorem removed_form (H : Matrix V V ℝ) {i : V} (hu : u i = 0) :
    qform (removed H i) u = qform H u := by
  rw [qform,qform,dotProduct,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i
  · simp [hj,hu]
  rw [removed_action H hj hu (fun _ _ => rfl)]

/-- Equation (12) for the actual second eigenvalue. The trial is zero at
the selected site and strictly positive everywhere else. -/
theorem equation_twelve [Nontrivial V] (hh : H.IsHermitian) (h : IsStoquastic H)
    (i : V) (hu : u i = 0) (hp : ∀ j, j ≠ i → 0 < u j)
    (hE : ∀ j, j ≠ i → E ≤ (H *ᵥ u) j/u j) : E ≤ second hh := by
  let v (j : V) := if j = i then (1:ℝ) else u j
  have hv (j : V) : 0 < v j := by
    unfold v
    split
    · exact one_pos
    · exact hp j ‹_›
  have he (j : V) (hj : j ≠ i) : v j = u j := by simp [v,hj]
  apply second_site hh i
  intro x hx
  rw [← removed_form H hx]
  refine omit_row (removed_sign h i) hv i ?_ hx
  intro j hj
  rw [he j hj,removed_action H hj hu he]
  exact (le_div_iff₀ (hp j hj)).mp (hE j hj)

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
