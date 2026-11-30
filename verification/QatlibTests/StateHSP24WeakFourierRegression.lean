/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.StateHSP24.MainResults.WeakFourierSampling
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# A two-coordinate StateHSP orbit

A coordinate swap acts on the unit vector with amplitudes (3/5) and (4/5).
The stabilizer is trivial, and the nonidentity overlap is (24/25).
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace QatlibTests.StateHSP24WeakFourierRegression

open Qatlib.Papers.StateHSP24.MainResults
open scoped BigOperators InnerProductSpace

/-- The coordinate transposition in the group of two-point permutations. -/
private def flip : Equiv.Perm (Fin 2) := Equiv.swap 0 1

/-- The permutation representation on the two-coordinate Hilbert space. -/
private def action :
    Equiv.Perm (Fin 2) →* (EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2)) where
  toFun := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
  map_one' := rfl
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro v
    apply PiLp.ext
    intro i
    change v (((g * h)⁻¹) i) = v (h⁻¹ (g⁻¹ i))
    rw [mul_inv_rev, Equiv.Perm.mul_apply]

/-- The trivial Fourier label, with its one-dimensional Hilbert space. -/
private def label :
    Equiv.Perm (Fin 2) →* (EuclideanSpace ℂ (Fin 1) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 1)) :=
  1

/-- A normalized state with unequal, nonzero real amplitudes. -/
private def state : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![(3 / 5 : ℂ), (4 / 5 : ℂ)]

/-- The trivial one-dimensional representation has constant character one. -/
private theorem label_character (g : Equiv.Perm (Fin 2)) : labelCharacter label g = 1 := by
  simp [labelCharacter, label]

/-- The coordinate formula for the norm of the chosen state. -/
private theorem state_inner : ⟪state, state⟫_ℂ = 1 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two]
  apply Complex.ext <;>
    norm_num [state, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]

/-- The nonidentity group element has a nonzero overlap strictly below one. -/
private theorem flip_inner : ⟪state, action flip state⟫_ℂ = (24 / 25 : ℂ) := by
  have hswap : action flip state = WithLp.toLp 2 ![(4 / 5 : ℂ), (3 / 5 : ℂ)] := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  rw [hswap]
  simp only [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two]
  apply Complex.ext <;>
    norm_num [state, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]

/-- The test state has Euclidean norm one. -/
private theorem state_norm : ‖state‖ = 1 := by
  have h : ‖state‖ ^ 2 = 1 := (norm_sq_eq_re_inner (𝕜 := ℂ) state).trans (by
    change (⟪state, state⟫_ℂ).re = 1
    exact congrArg Complex.re state_inner)
  nlinarith [norm_nonneg state]

/-- Two actual copies square the nontrivial overlap. -/
example :
    ⟪tensorCopies 2 state, tensorCopies 2 (action flip state)⟫_ℂ =
      (24 / 25 : ℂ)^2 := by
  rw [tensor_copies_inner, flip_inner]

/-- The Fourier block of the trivial label has the expected one-copy probability. -/
example : weakFourierProbability label (fun g => action g state) = 49 / 50 := by
  have hg (x y : Equiv.Perm (Fin 2)) :
      ⟪action x state, action y state⟫_ℂ = ⟪state, action (x⁻¹ * y) state⟫_ℂ := by
    have h : action x * action (x⁻¹ * y) = action y := by rw [← map_mul]; simp
    calc
      _ = ⟪action x state, (action x * action (x⁻¹ * y)) state⟫_ℂ := by rw [h]
      _ = _ := (action x).inner_map_map state _
  have hG : Finset.univ = ({1, flip} : Finset (Equiv.Perm (Fin 2))) := by decide
  have hflip : flip ≠ 1 := by decide
  rw [weak_fourier_probability_eq label _ (fun g => ⟪state, action g state⟫_ℂ) hg]
  simp only [label_character, one_mul]
  rw [hG, Finset.sum_insert (by simpa only [Finset.mem_singleton] using hflip.symm),
    Finset.sum_singleton]
  simp only [map_one, LinearIsometryEquiv.coe_one, id_eq, state_inner, flip_inner]
  norm_num [Fintype.card_perm, Complex.div_re, Complex.normSq_apply]

/-- The projection onto the factor acting by coordinate permutations. -/
private def firstFactor :
    Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) →* Equiv.Perm (Fin 2) where
  toFun := Prod.fst
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The coset formula on a four-element group whose two-element kernel fixes the state. -/
example :
    let G := Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)
    let H := firstFactor.ker
    weakFourierProbability (label.comp firstFactor) (fun g => action g.1 state) =
      (1 / 4 : ℝ) * (∑ c : G ⧸ H, ∑ h : H,
        labelCharacter (label.comp firstFactor) (c.out * h) *
          ⟪state, action c.out.1 state⟫_ℂ).re := by
  dsimp only
  have h := weak_fourier_probability_cosets (label.comp firstFactor)
    (action.comp firstFactor) state firstFactor.ker Quotient.out
    Quotient.out_eq' (fun h => by
      have hh : firstFactor h = 1 := h.property
      change action (firstFactor h) state = state
      simp [hh])
  simpa [Fintype.card_perm, firstFactor] using h

/-- The swap character of the nontrivial permutation action obeys the dimension bound. -/
example : ‖labelCharacter action flip‖ ≤ 2 := by
  simpa using norm_label_character_le action flip

/-- At two copies the bound controls the deviation from the ideal probability `1/2`. -/
example :
    |weakFourierProbability label (fun g => tensorCopies 2 (action g state)) - 1 / 2| ≤
      Real.exp (-(1 / 25 : ℝ) * 2) := by
  classical
  have hfix (g : (⊥ : Subgroup (Equiv.Perm (Fin 2)))) : action g state = state := by
    have hg : (g : Equiv.Perm (Fin 2)) = 1 := g.property
    simp [hg]
  have hgap (g : Equiv.Perm (Fin 2)) (hg : g ∉ (⊥ : Subgroup (Equiv.Perm (Fin 2)))) :
      ‖⟪state, action g state⟫_ℂ‖ ≤ 1 - (1 / 25 : ℝ) := by
    have hc : ∀ p : Equiv.Perm (Fin 2), p = 1 ∨ p = flip := by decide
    rcases hc g with rfl | rfl
    · exact (hg (Subgroup.one_mem _)).elim
    · rw [flip_inner]
      norm_num [norm_div]
  have hb := weak_fourier_tensor_error_le label action state state_norm ⊥
    hfix (1 / 25) (by norm_num) hgap 2
  have hsum : (∑ g : Equiv.Perm (Fin 2), if g ∈ (⊥ : Subgroup (Equiv.Perm (Fin 2)))
      then labelCharacter label g else 0) = 1 := by
    simp [Subgroup.mem_bot, label_character]
  rw [hsum] at hb
  norm_num [Fintype.card_perm] at hb ⊢
  exact hb

#print axioms tensor_copies_inner
#print axioms weak_fourier_probability_eq
#print axioms weak_fourier_probability_cosets
#print axioms norm_label_character_le
#print axioms weak_fourier_tensor_error_le

end QatlibTests.StateHSP24WeakFourierRegression
