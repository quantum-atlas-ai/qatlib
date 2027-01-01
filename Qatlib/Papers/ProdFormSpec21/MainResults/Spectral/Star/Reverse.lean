/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact inverse product and its phase at an arbitrary eigenvalue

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

/-- One step uses precisely the two sums from the local decomposition. -/
theorem forward (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (t : ℝ) :
    productStep t (labelledLayers (term σ) (rows r)) =
      HamiltonianEvolution (layer σ false) t * HamiltonianEvolution (layer σ true) t := by
  simp [layers, productStep]

/-- Evolution followed by the same evolution at negative time cancels. -/
theorem inverse_pair (A : Matrix (Fin D) (Fin D) ℂ) (t : ℝ) :
    HamiltonianEvolution A t * HamiltonianEvolution A (-t) = 1 := by
  rw [← hamiltonianEvolution_add, add_neg_cancel]
  simp

/-- The reverse evolution has the two opposite pulses in reverse order. -/
theorem backward (h : HamiltonianEvolution A t =
    productStep t (labelledLayers (term σ) (rows r))) :
    HamiltonianEvolution A (-t) = HamiltonianEvolution (layer σ true) (-t) *
      HamiltonianEvolution (layer σ false) (-t) := by
  have hx : HamiltonianEvolution A t * (HamiltonianEvolution (layer σ true) (-t) *
      HamiltonianEvolution (layer σ false) (-t)) = 1 := by
    rw [h, forward, Matrix.mul_assoc, ← Matrix.mul_assoc (HamiltonianEvolution (layer σ true) t),
      inverse_pair, one_mul, inverse_pair]
  have hy : HamiltonianEvolution A (-t)*HamiltonianEvolution A t = 1 := by
    rw [← hamiltonianEvolution_add, neg_add_cancel]
    simp
  calc
    _ = HamiltonianEvolution A (-t) * (HamiltonianEvolution A t *
        (HamiltonianEvolution (layer σ true) (-t)*HamiltonianEvolution (layer σ false) (-t))) :=
      by rw [hx, mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, hy, one_mul]

/-- The Hermitian part of a general effective evolution is the cosine
of its real energy on every eigenvector. -/
theorem eigen_cosine (he : A *ᵥ f = (E:ℂ) • f) (t : ℝ) (u : Fin D) :
    (HamiltonianEvolution A t *ᵥ f) u + (HamiltonianEvolution A (-t) *ᵥ f) u =
      2*(Real.cos (E*t):ℂ)*f u := by
  have hs (a : ℝ) := Qatlib.Papers.AnalogDigital96.MainResults.hamiltonianEvolution_eigenvector
    A f E a he
  rw [hs, hs, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← add_mul]
  exact congrArg (fun x : ℂ => x*f u) (phase_sum t E)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star
