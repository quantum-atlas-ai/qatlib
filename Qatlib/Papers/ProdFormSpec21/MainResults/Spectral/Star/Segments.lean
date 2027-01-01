/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Clock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An unbounded segment requirement at the binary precision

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

open Filter

/-- At least this much coherent phase bias is present for each principal
energy, irrespective of the correspondence chosen between eigenvectors. -/
theorem phase_floor (hr : 0 < r) (hL : 0 < L)
    (h : Effective (productStep (duration r/L) (labelledLayers (term σ) (rows r))) A
      (duration r/L)) (j : Fin D) :
    1/(1024*(L:ℝ)^2) ≤ duration r * |h.1.eigenvalues j - target r| := by
  obtain ⟨ha, hb⟩ := short hr hL
  have hv : 0 ≤ duration r := by unfold duration; positivity
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (all_levels hr ha hb h j) hv)
  unfold duration
  field_simp
  ring

/-- The energy condition (36) alone forces at least a square-root
number of steps. This is a necessary condition on this specified product. -/
theorem necessary (hr : 0 < r) (hL : 0 < L)
    (h : Effective (productStep (duration r/L) (labelledLayers (term σ) (rows r))) A
      (duration r/L)) (j : Fin D)
    (he : duration r * |h.1.eigenvalues j - target r| ≤ duration r) :
    r ≤ 256*L^2 := by
  have hh := (phase_floor hr hL h j).trans he
  unfold duration at hh
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hh
  exact_mod_cast (show (r:ℝ) ≤ 256*L^2 by linarith only [hh])

/-- No fixed multiplicative constant, even with one extra step for
rounding, bounds a valid segment choice by the expression in (39). -/
theorem no_segment_scale (C : ℝ) (hc : 0 ≤ C) :
    ∀ᶠ r : ℕ in atTop, ∀ D : ℕ, ∀ σ : Fin D ≃ (Fin (r+r+1) → Bool),
      ∀ L : ℕ, 0 < L →
      ∀ A, ∀ h : Effective (productStep (duration r/L) (labelledLayers (term σ) (rows r))) A
        (duration r/L), ∀ j,
      duration r * |h.1.eigenvalues j - target r| ≤ duration r →
      C*stepsScale (size r) (duration r) (duration r) (1/4)+1 < L := by
  obtain ⟨n, hn⟩ := exists_nat_gt (256*(3*C+1)^2)
  filter_upwards [eventually_ge_atTop n, eventually_ge_atTop 1] with r hx hr
  intro D σ L hL A h j he
  have hh : (r:ℝ) ≤ 256*L^2 := by exact_mod_cast necessary hr hL h j he
  have hu := hn.trans_le ((Nat.cast_le.mpr hx).trans hh)
  have hv : 3*C+1 < (L:ℝ) :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) (by linarith only [hu])
  linarith only [hv, mul_le_mul_of_nonneg_left (scale_bounds hr).2 hc]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star
