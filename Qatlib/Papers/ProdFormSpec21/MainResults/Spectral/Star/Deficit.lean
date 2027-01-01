/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Peak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Energy separation when any leaf is occupied

We use the normalized local Hamiltonian assumption in Lemma 3 of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

open PhaseCircuit

variable {D r n m k L : ℕ} {t δ a b c d h E F x y : ℝ}
variable {σ : Fin D ≃ (Fin (r+r+1) → Bool)} {j : Fin (r+r+1)}
variable {i l : Fin r} {u v z : Fin D}
variable {P Q A B : Matrix (Fin D) (Fin D) ℂ}
variable {f g : Fin D → ℂ}

/-- The energy of a nonvanishing coordinate must square to the sum
of the two squared active counts of that coordinate. -/
theorem square_energy (he : total σ *ᵥ f = (E:ℂ) • f) (hu : f u ≠ 0) :
    E^2 = (count σ false u)^2 + (count σ true u)^2 := by
  have h := total_square σ f u
  rw [he, mulVec_smul, he, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← pow_two] at h
  have h' := mul_right_cancel₀ hu h
  exact_mod_cast h'

/-- If one of the leaves is on, one active count is at most r−1. -/
theorem sector_deficit (ha : u ≠ empty σ) (hb : u ≠ flip σ (empty σ)) :
    (count σ false u)^2 + (count σ true u)^2 ≤ (r:ℝ)^2 + (r-1:ℝ)^2 := by
  have hx : ∃ p, σ u (leaf p) = true := by
    by_contra! hn
    have he := alternatives (σ := σ) (u := u) (by simpa using hn)
    exact he.elim ha hb
  obtain ⟨⟨b,i⟩, hi⟩ := hx
  have hm := one_less hi
  obtain ⟨hl, hu⟩ := count_bounds σ false u
  obtain ⟨hl', hu'⟩ := count_bounds σ true u
  cases b
  · change count σ false u + 1 ≤ r at hm
    rw [add_comm ((r:ℝ)^2)]
    exact add_le_add (pow_le_pow_left₀ hl (by linarith) 2) (pow_le_pow_left₀ hl' hu' 2)
  change count σ true u + 1 ≤ r at hm
  exact add_le_add (pow_le_pow_left₀ hl hu 2) (pow_le_pow_left₀ hl' (by linarith) 2)

/-- This deficit yields a size-independent separation from the target. -/
theorem strict_deficit (hr : 0 < r) (hx : (r:ℝ)^2+(r-1:ℝ)^2 ≥ E^2) :
    E < target r-1/4 := by
  have hu : Real.sqrt 2 ≤ 3/2 := by rw [Real.sqrt_le_iff]; norm_num
  have hl : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hh : (1:ℝ) ≤ r := by exact_mod_cast hr
  have ht : 1 ≤ target r := one_le_mul_of_one_le_of_one_le hl hh
  have ha : target r ≤ 3/2*r := mul_le_mul_of_nonneg_right hu (by positivity)
  have he : E^2 < (target r-1/4)^2 := by
    nlinarith only [target_sq r, hh, ha, hx]
  exact lt_of_pow_lt_pow_left₀ 2 (by linarith) he

/-- A window about the upper energy has no support outside the distinguished sector. -/
theorem isolated_support (hr : 0 < r) (he : total σ *ᵥ f = (E:ℂ) • f)
    (hn : target r-1/4 ≤ E) (ha : u ≠ empty σ) (hb : u ≠ flip σ (empty σ)) :
    f u = 0 := by
  by_contra h
  exact hn.not_gt (strict_deficit hr ((square_energy he h).trans_le (sector_deficit ha hb)))

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star
