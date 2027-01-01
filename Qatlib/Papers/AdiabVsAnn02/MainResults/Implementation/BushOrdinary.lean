/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushMinimize
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Restoring the ordinary number of leaves in the two-term expansion

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {X Y Z S A B : ℕ → ℝ} {I J : ℕ → ℕ} {H G₁ G₂ : ℕ → ℕ → ℝ}
variable {C M : ℝ} {r₁ r₂ : ℕ}
variable {L₁ L₂ : ℕ → ℕ} {U V W Y₁ Y₂ Z₁ Z₂ : ℕ → ℕ → ℝ}
variable {F₁ F₂ : ℕ → ℕ → ℝ × ℝ}

/-- The paper counts ordinary leaves in the denominator. -/
def leafUnit (n : ℕ) := ((n:ℝ)^(1/3:ℝ))⁻¹

/-- Inverse cube root in the leaf convention. -/
theorem leaf_cube (hn : 1 ≤ n) :
    0 < leafUnit n ∧ leafUnit n ≤ 1 ∧ (n:ℝ)*leafUnit n^3 = 1 := by
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hx := zero_lt_one.trans_le hp
  rw [leafUnit]
  refine ⟨by positivity,inv_le_one_of_one_le₀ (one_le_rpow hp (by norm_num)),?_⟩
  rw [inv_pow,show (1/3:ℝ) = ((3:ℕ):ℝ)⁻¹ by norm_num,rpow_inv_natCast_pow hx.le
    (by decide),mul_inv_cancel₀ hx.ne']

/-- The two cube roots differ by at most an inverse leaf count. -/
theorem leaf_difference (hn : 1 ≤ n) :
    0 ≤ leafUnit n-core n ∧ (n:ℝ)*(leafUnit n-core n) ≤ 1 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨hx,_,hh⟩ := leaf_cube hn
  have hd := core_pos n
  have ht := core_cube n
  rw [N] at ht
  have he : (n:ℝ)*(leafUnit n-core n)*(leafUnit n^2+leafUnit n*core n+core n^2) =
      core n^3 := by linarith only [hh,ht]
  have hw : 0 < leafUnit n^2+leafUnit n*core n+core n^2 := by positivity
  have h₀ : 0 ≤ (n:ℝ)*(leafUnit n-core n) :=
    nonneg_of_mul_nonneg_left ((pow_pos hd 3).le.trans_eq he.symm) hw
  refine ⟨nonneg_of_mul_nonneg_right h₀ hp,?_⟩
  apply le_of_mul_le_mul_right _ hw
  rw [he,one_mul]
  linarith only [mul_le_mul_of_nonneg_left (core_le_one n) (sq_nonneg (core n)),
    sq_nonneg (leafUnit n),mul_pos hx hd]

/-- The difference of the squares is controlled in the same units. -/
theorem leaf_square (hn : 1 ≤ n) :
    0 ≤ leafUnit n^2-core n^2 ∧ (n:ℝ)*(leafUnit n^2-core n^2) ≤ 2 := by
  obtain ⟨hl,hu⟩ := leaf_difference hn
  have hp := core_pos n
  obtain ⟨hx,hv,_⟩ := leaf_cube hn
  rw [sq_sub_sq]
  exact ⟨mul_nonneg (by positivity) hl,by
    rw [mul_left_comm,mul_comm _ ((n:ℝ)*_)]
    exact (mul_le_of_le_one_left (by positivity) hu).trans (by linarith only [hv,core_le_one n])⟩

/-- The paper's real exponents agree with the two powers of the leaf unit. -/
theorem leaf_terms (n : ℕ) (A B : ℝ) :
    A/(n:ℝ)^(1/3:ℝ) = A*leafUnit n ∧ B/(n:ℝ)^(2/3:ℝ) = B*leafUnit n^2 := by
  refine ⟨div_eq_mul_inv _ _,?_⟩
  rw [leafUnit,inv_pow,← rpow_natCast,← rpow_mul (Nat.cast_nonneg _),div_eq_mul_inv]
  norm_num

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
