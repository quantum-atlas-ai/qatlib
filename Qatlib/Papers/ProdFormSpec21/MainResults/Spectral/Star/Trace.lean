/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Phases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The Hermitian part of the ordered step on every sector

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


/-- The two real scalar phases have the indicated cosine sum. -/
theorem phase_sum (t a : ℝ) :
    ChainDepth.rotate t a + ChainDepth.rotate (-t) a = 2 * (Real.cos (a*t):ℂ) := by
  rw [spin_phase, spin_phase, mul_neg, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

/-- Scalar action of the sum of the forward product and its inverse.
No reordering of the two banks occurs in the forward circuit. -/
theorem sector_trace (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (t : ℝ)
    (f : Fin D → ℂ) (u : Fin D) :
    (HamiltonianEvolution (layer σ false) t *ᵥ
      (HamiltonianEvolution (layer σ true) t *ᵥ f)) u +
    (HamiltonianEvolution (layer σ true) (-t) *ᵥ
      (HamiltonianEvolution (layer σ false) (-t) *ᵥ f)) u =
      2 * ((Real.cos (count σ false u*t) * Real.cos (count σ true u*t):ℝ):ℂ) * f u := by
  have hs : Real.cos (count σ true u * sign σ u * t) = Real.cos (count σ true u*t) := by
    unfold sign
    split <;> simp
  rw [x_exponential, z_exponential, z_exponential, z_exponential, x_exponential,
    opposite, count_flip, mul_neg, negative_phase, mul_neg, Real.sin_neg, Real.cos_neg,
    Complex.ofReal_neg]
  have hz := phase_sum t (count σ true u * sign σ u)
  rw [hs] at hz
  rw [Complex.ofReal_mul]
  linear_combination (Real.cos (count σ false u*t):ℂ) * f u * hz

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star
