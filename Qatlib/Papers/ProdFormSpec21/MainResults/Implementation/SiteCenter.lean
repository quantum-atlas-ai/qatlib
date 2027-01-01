/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.SiteRead
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Locality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The central X and Z actions on a physical register

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace OneSite



/-- The X matrix at the centre agrees with the full-register bit flip. -/
theorem bitFlip (σ : Fin D ≃ (Fin (m+m+1) → Bool)) :
    place σ 0 pauliX = Star.switch σ := by
  have hx (a b : Bool) :
      pauliX (finTwoEquiv.symm a) (finTwoEquiv.symm b) = if (!a) = b then 1 else 0 := by
    cases a <;> cases b <;> norm_num [finTwoEquiv,pauliX]
  ext i l
  rw [read,hx,Star.switch,Matrix.of_apply]
  by_cases hf : Star.flip σ i = l
  · subst l
    have hx' : ∀ q, q ≠ 0 → σ i q = σ (Star.flip σ i) q :=
      fun q h => (Star.other h σ i).symm
    rw [ite_eq_left hx',Star.center,ite_eq_left rfl,ite_eq_left rfl]
  · rw [ite_eq_right hf]
    split
    · rename_i h
      apply ite_eq_right
      intro hc
      apply hf
      apply σ.injective
      funext q
      by_cases hq : q = 0
      · subst q
        exact (Star.center σ i).trans hc
      exact (Star.other hq σ i).trans (h q hq)
    · rfl

/-- The Z matrix is the diagonal sign of the central bit. -/
theorem bitSign (σ : Fin D ≃ (Fin (m+m+1) → Bool)) :
    place σ 0 pauliZ = Matrix.diagonal (fun i => (Star.sign σ i:ℂ)) := by
  have hz (a b : Bool) : pauliZ (finTwoEquiv.symm a) (finTwoEquiv.symm b) =
      if a = b then (if a then -1 else 1) else 0 := by
    cases a <;> cases b <;> norm_num [finTwoEquiv,pauliZ]
  ext i l
  rw [read,hz,diagonal_apply]
  by_cases hi : i = l
  · subst l
    cases hv : σ i 0 <;> simp [Star.sign,hv]
  · rw [ite_eq_right hi]
    split
    · rename_i h
      apply ite_eq_right
      exact fun hc => hi (σ.injective (funext fun q => by
        by_cases e : q = 0
        · rwa [e]
        exact h q e))
    · rfl

end OneSite

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
