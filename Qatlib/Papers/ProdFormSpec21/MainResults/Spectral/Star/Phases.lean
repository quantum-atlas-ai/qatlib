/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Basis
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The forward X and Z exponentials on each computational pair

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

open ChainDepth

/-- Real and imaginary parts of the signed scalar phase. -/
theorem spin_phase (t a : ℝ) :
    ChainDepth.rotate t a = (Real.cos (a*t):ℂ) - (Real.sin (a*t):ℂ)*Complex.I := by
  rw [ChainDepth.rotate, show -Complex.I * t * (a:ℂ) = -((a*t:ℝ):ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I, Complex.sin_neg, Complex.cos_neg,
    Complex.ofReal_cos, Complex.ofReal_sin]
  ring

/-- Opposite times or energies give the same reversed phase. -/
theorem negative_phase (t a : ℝ) :
    ChainDepth.rotate t (-a) = ChainDepth.rotate (-t) a := by
  rw [ChainDepth.rotate, ChainDepth.rotate, Complex.ofReal_neg, Complex.ofReal_neg]
  congr 1
  ring

/-- The diagonal pulse evaluates at a single active count. -/
theorem z_exponential (σ : Fin D ≃ (Fin (r+r+1) → Bool))
    (t : ℝ) (f : Fin D → ℂ) (u : Fin D) :
    (HamiltonianEvolution (layer σ true) t *ᵥ f) u =
      ChainDepth.rotate t (count σ true u*sign σ u) * f u := by
  simpa only [basis, single_dotProduct, one_mul] using
    row_phase (layer_symmetric σ true) (z_basis σ u) t f

/-- The first layer ChainDepth.rotates the central bit by an angle that depends only on
the first bank. The formula applies to an arbitrary vector in the full space. -/
theorem x_exponential (σ : Fin D ≃ (Fin (r+r+1) → Bool))
    (t : ℝ) (f : Fin D → ℂ) (u : Fin D) :
    (HamiltonianEvolution (layer σ false) t *ᵥ f) u =
      (Real.cos (count σ false u*t):ℂ) * f u -
        (Real.sin (count σ false u*t):ℂ) * Complex.I * f (flip σ u) := by
  have ha := row_phase (layer_symmetric σ false) (x_plus σ u) t f
  have hb := row_phase (layer_symmetric σ false) (x_minus σ u) t f
  simp only [basis, add_dotProduct, sub_dotProduct, single_dotProduct, one_mul, spin_phase,
    neg_mul, Real.sin_neg, Real.cos_neg, Complex.ofReal_neg] at ha hb
  linear_combination (1/2:ℂ)*ha + (1/2:ℂ)*hb

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star
