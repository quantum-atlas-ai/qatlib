/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Plane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Eigenvalue comparison by the variational principle

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {V : Type} [Fintype V] [DecidableEq V] {H A B : Matrix V V ℝ}
variable {x y u v z : V → ℝ} {E F G a b c d t s : ℝ}


/-- A form comparison, including a constant energy shift, passes to the lowest level. -/
theorem low_compare [Nonempty V] (ha : A.IsHermitian) (hb : B.IsHermitian) (d : ℝ)
    (h : ∀ x : V → ℝ, qform A x ≤ qform B x + d*(x ⬝ᵥ x)) :
    low ha ≤ low hb + d := by
  have he := (trial ha (ground hb)).trans (h _)
  rwa [qform_of_eigenvector _ _ _ (ground_eq hb),ground_unit,mul_one,mul_one,mul_one] at he

/-- Rayleigh lower bound for a single coordinate constraint. -/
theorem second_site [Nontrivial V] (h : H.IsHermitian) (i : V)
    (he : ∀ x : V → ℝ, x i = 0 → E * (x ⬝ᵥ x) ≤ qform H x) :
    E ≤ second h := by
  obtain ⟨v,hv,hp,hu⟩ := plane_trial h (Pi.single i 1)
  rw [single_dotProduct,one_mul] at hv
  exact le_of_mul_le_mul_right ((he v hv).trans hu) hp

/-- Norm-sized form errors control the second level as well, including at crossings. -/
theorem second_compare [Nontrivial V] (ha : A.IsHermitian) (hb : B.IsHermitian) (d : ℝ)
    (h : ∀ x : V → ℝ, qform A x ≤ qform B x + d*(x ⬝ᵥ x)) :
    second ha ≤ second hb + d := by
  obtain ⟨v,hv,hp,hu⟩ := plane_trial hb (ground ha)
  rw [dotProduct_comm] at hv
  have hl := penalty ha v
  rw [hv,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at hl
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul]
  exact (hl.trans (h v)).trans (add_le_add_left hu _)

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
