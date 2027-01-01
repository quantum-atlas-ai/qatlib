/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.Cheeger
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The full-support reversible chain in the square-root stationary basis

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


open Qatlib.Concepts.GraphSpectral.SpectralCheeger

variable {P : ReversibleFlow V}

namespace Balanced

/-- The graph of the walk may have loops. Each entry uses the weight of the ordered pair. -/
def kernel (P : ReversibleFlow V) : Matrix V V ℝ :=
  Matrix.of fun i j => P.weight i j/P.mass i

/-- The positive stationary amplitude. -/
def root (P : ReversibleFlow V) (i : V) := Real.sqrt (P.mass i)

omit [DecidableEq V] in
/-- The square-root coordinates recover the mass even where it vanishes. -/
theorem mass (P : ReversibleFlow V) (i : V) : P.mass i = root P i^2 :=
  (Real.sq_sqrt (P.mass_nonneg i)).symm

omit [DecidableEq V] in
/-- Full support is exactly what is needed for invertibility of this coordinate change. -/
theorem positive (hp : ∀ i, 0 < P.mass i) (i : V) : 0 < root P i :=
  Real.sqrt_pos_of_pos (hp i)

omit [DecidableEq V] in
/-- The distinguished zero mode is normalized by the total probability condition. -/
theorem unit (P : ReversibleFlow V) : root P ⬝ᵥ root P = 1 := by
  simp only [dotProduct,← sq,← mass,P.total]

/-- The symmetric matrix similar to the transition kernel. -/
def normalized (P : ReversibleFlow V) : Matrix V V ℝ :=
  Matrix.of fun i j => P.weight i j/(root P i*root P j)

/-- The corresponding normalized Laplacian. -/
def lap (P : ReversibleFlow V) : Matrix V V ℝ := 1-normalized P

omit [DecidableEq V] in
/-- Reversibility gives an ordinary real symmetric eigenproblem. -/
theorem hermitian (P : ReversibleFlow V) : (normalized P).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [normalized,of_apply,star_trivial]
  rw [P.symm,mul_comm]

/-- The ordered levels of this matrix read the transition spectrum in reverse. -/
theorem lap_real (P : ReversibleFlow V) : (lap P).IsHermitian :=
  Matrix.isHermitian_one.sub (hermitian P)

/-- Expand the change of basis before canceling any square roots. -/
theorem similarity (hp : ∀ i, 0 < P.mass i) :
    diagonal (root P) * kernel P * diagonal (fun i => (root P i)⁻¹) = normalized P := by
  ext i j
  rw [mul_diagonal,diagonal_mul,kernel,normalized,of_apply,of_apply,mass P i]
  field_simp [(positive hp i).ne',(positive hp j).ne']

/-- Recover the transition spectrum including algebraic multiplicities. -/
theorem charpoly_eq (hp : ∀ i, 0 < P.mass i) :
    (kernel P).charpoly = (normalized P).charpoly := by
  have he : diagonal (fun i => (root P i)⁻¹) * diagonal (root P) = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      simp [(positive hp i).ne']
    · simp [h]
  rw [← similarity hp,charpoly_mul_comm,← Matrix.mul_assoc,he,one_mul]

omit [DecidableEq V] in
/-- Acting on square-root weighted coordinates amounts to a transition of the observable. -/
theorem apply_normalized (hp : ∀ i, 0 < P.mass i) (f : V → ℝ) (i : V) :
    (normalized P *ᵥ (root P*f)) i = (∑ j, P.weight i j*f j)/root P i := by
  simp only [normalized,mulVec,dotProduct,of_apply,Pi.mul_apply,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  field_simp [(positive hp i).ne',(positive hp j).ne']

/-- The constant function becomes a null vector. -/
theorem stationary (hp : ∀ i, 0 < P.mass i) : lap P *ᵥ root P = 0 := by
  rw [lap,sub_mulVec,one_mulVec,sub_eq_zero]
  funext i
  have he := apply_normalized hp 1 i
  simp only [mul_one,Pi.one_apply,P.row_sum] at he
  rw [he,mass P i]
  field_simp [(positive hp i).ne']

end Balanced

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
