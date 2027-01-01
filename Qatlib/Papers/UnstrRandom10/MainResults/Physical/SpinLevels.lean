/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.SpinForm
public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.BitsTotal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Identifying the lowest two ordered eigenvalues

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}


namespace ProductState

/-- Ground energy on the independent-spin path. -/
theorem first (n : ℕ) (hs : 0 ≤ s) :
    energy (Equiv.refl (Bits n)) s = n*base s := by
  obtain ⟨⟨v,hv,he⟩,lo⟩ := energy_lowest (Equiv.refl (Bits n)) s
  have hw : wave s (origin n) ≠ 0 := by
    intro h
    simpa [h] using wave_pos hs (origin n)
  refine le_antisymm ?_ ?_
  · simpa only [label,weight_origin,Nat.cast_zero,mul_zero,add_zero]
      using lo _ _ hw (wave_eq s (origin n))
  have e := lower (E := n*base s) hs v fun b _ =>
    le_add_of_nonneg_right (mul_nonneg (split_pos s).le (Nat.cast_nonneg _))
  rw [qform_of_eigenvector _ _ _ he] at e
  exact le_of_mul_le_mul_right e (mass_pos hv)

/-- All states perpendicular to the product ground direction pay one splitting. -/
theorem next_le (n : ℕ) [NeZero n] (hs : 0 ≤ s) :
    n*base s+splitSize s ≤ upper (cost (Equiv.refl (Bits n))) s := by
  obtain ⟨v,hv,hm,he⟩ := plane_trial
    (field_hermitian (cost (Equiv.refl (Bits n))) s) (wave s (origin n))
  apply le_of_mul_le_mul_right _ hm
  refine le_trans (lower hs v ?_) he
  intro b hb
  have hn : b ≠ origin n := by rintro rfl;exact hb hv
  have hw : 1 ≤ (weight b:ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt zero_weight.mp hn)
  exact add_le_add_right (le_mul_of_one_le_right (split_pos s).le hw) _

/-- A single excited spin attains the lower bound and is orthogonal to any ground state. -/
theorem next_ge (n : ℕ) [NeZero n] (hs : 0 ≤ s) :
    upper (cost (Equiv.refl (Bits n))) s ≤ n*base s+splitSize s := by
  let x := turn 0 (origin n)
  let h := field_hermitian (cost (Equiv.refl (Bits n))) s
  have h0 : low h = n*base s := first n hs
  have h1 : label s x = n*base s+splitSize s := by simp [label,x,turn_origin]
  have ew : field (cost (Equiv.refl (Bits n))) s *ᵥ wave s x =
      (n*base s+splitSize s) • wave s x := h1 ▸ wave_eq s x
  have em := move h (wave s x) (ground h)
  rw [ground_eq,h0,ew,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    dotProduct_comm (ground h)] at em
  have ez : wave s x ⬝ᵥ ground h = 0 := by
    by_contra hn
    have := mul_right_cancel₀ hn em
    linarith [split_pos s]
  have t := penalty h (wave s x)
  rw [ez,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero,
    qform_of_eigenvector _ _ _ ew] at t
  exact le_of_mul_le_mul_right t (wave_pos hs x)

end ProductState

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
