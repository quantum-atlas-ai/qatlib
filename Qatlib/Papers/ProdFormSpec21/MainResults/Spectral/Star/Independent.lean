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
# Independence of the star interactions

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

/-- Select the central zero bit and disable all controls except one. -/
def probe (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (p : Bool × Fin r) : Fin D :=
  σ.symm (fun j => decide (j ≠ 0 ∧ j ≠ leaf p))

/-- Row sums on the selected bit strings recover the individual coefficients. -/
theorem row_test (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (p q : Bool × Fin r) :
    (term σ q *ᵥ (fun _ => 1)) (probe σ p) = if q = p then 1 else 0 := by
  have h : active σ q (probe σ p) = if q = p then 1 else 0 := by
    simp [active, probe, leaf_ne, (leaf_injective r).eq_iff]
  have hs : sign σ (probe σ p) = 1 := by simp [sign, probe]
  rcases q with ⟨_ | _,i⟩ <;> simp [term, x_action, z_action, h, hs, apply_ite Complex.ofReal]

/-- Even complex linear combinations of distinct star terms can never
vanish unless every coefficient is zero. In particular the increase in
central strength does not use repeated or redundant interactions. -/
theorem independent (σ : Fin D ≃ (Fin (r+r+1) → Bool)) : LinearIndependent ℂ (term σ) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg p => ?_
  have h := congrArg (fun A => (A *ᵥ (fun _ => 1)) (probe σ p)) hg
  simp only [sum_mulVec, Finset.sum_apply, smul_mulVec, Pi.smul_apply, row_test, smul_eq_mul,
    zero_mulVec, Pi.zero_apply] at h
  simpa using h

/-- No two edges describe the same physical operator. -/
theorem distinct_terms (σ : Fin D ≃ (Fin (r+r+1) → Bool)) : Function.Injective (term σ) :=
  (independent σ).injective

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star
