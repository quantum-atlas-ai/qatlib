/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Instance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A fixed target phase at arbitrarily fine binary resolution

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

/-- The scale in (39) remains bounded at a binary precision exactly equal
to the duration, while the phase stays fixed and nonzero. -/
theorem binary_scales (n : ℕ) :
    let r := 2^n
    let ξ := 1/(2^(n+2):ℝ)
    duration r = ξ ∧ duration r * target r = Real.sqrt 2/4 ∧
      2 ≤ stepsScale (size r) (duration r) ξ (1/4) ∧
      stepsScale (size r) (duration r) ξ (1/4) ≤ 3 := by
  have hp : 0 < 2^n := Nat.two_pow_pos n
  exact ⟨binary n, target_phase hp, by rw [← binary]; exact scale_bounds hp⟩

/-- For each proposed constant, every segment count up to the rounded
formula fails (36) at all sufficiently fine binary precisions. The product
and the true Hamiltonian are those of the two actual commuting banks. -/
theorem binary_failure (C : ℝ) (hc : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, let r := 2^n
    let ξ := 1/(2^(n+2):ℝ)
    let σ := register r
    ∀ L : ℕ, 0 < L → (L:ℝ) ≤ C*stepsScale (size r) (duration r) ξ (1/4)+1 →
      let U := productStep (duration r/L) (labelledLayers (term σ) (rows r))
      (∃ A, Effective U A (duration r/L)) ∧
      ∀ A, ∀ h : Effective U A (duration r/L), ∀ j,
        ξ < duration r * |h.1.eigenvalues j - target r| := by
  have ht : Tendsto (fun n : ℕ => (2:ℕ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually (no_segment_scale C hc)] with n hh
  dsimp only
  rw [← binary]
  intro L hL hz
  refine ⟨admitted (register _) (short (Nat.two_pow_pos n) hL).1, ?_⟩
  intro A h j
  exact lt_of_not_ge fun he => hz.not_gt (hh _ (register _) L hL A h j he)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star
