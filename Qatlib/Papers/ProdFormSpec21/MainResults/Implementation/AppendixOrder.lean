/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.PauliBracket
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.LogExpansion
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The reversed sign of the first correction in Appendix B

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


namespace Appendix

open PhaseCircuit Filter Set
variable {C : ℝ}


/-- The residual after using the larger-index-first bracket and the negative
imaginary coefficient together, for the order exp(−itA) exp(−itB). -/
def printed (F A B : Matrix (Fin D) (Fin D) ℂ) (t : ℝ) :=
  F - (A+B) - (t/2) • rotate (pfComm B A)

/-- The two linear corrections are opposite, so their difference is a full bracket. -/
theorem wrong_sign (F A B : Matrix (Fin D) (Fin D) ℂ) (t : ℝ) :
    printed F A B t - omitted F [A,B] t = t • rotate (pfComm A B) := by
  have hp : pfComm B A = -pfComm A B := by rw [pfComm,pfComm,neg_sub]
  have hh : leading [A,B] = pfComm A B := by simp [leading,pfComm]
  rw [printed,omitted,hp,hh,List.sum_cons,List.sum_singleton,rotate,rotate,smul_neg]
  module

/-- An explicit lower bound on the resulting residual along the true principal branch. -/
theorem residual (ha : A.IsHermitian) (hb : B.IsHermitian) (ht : 0 < t)
    (hm : t*mass [A,B] ≤ 1/10) (he : Effective (productStep t [A,B]) F t) :
    t*‖pfComm A B‖-8*t^2*mass [A,B]*budget [A,B] ≤ ‖printed F A B t‖ := by
  have hl : HermitianLayers [A,B] := by
    intro X hX
    simp at hX
    rcases hX with rfl|rfl <;> assumption
  have hh := norm_sub_le (printed F A B t) (omitted F [A,B] t)
  rw [wrong_sign,norm_smul,Real.norm_eq_abs,abs_of_pos ht,rotate_norm] at hh
  linarith only [hh,log_expansion hl ht hm he]

/-- This residual cannot be O(t²). A fixed real one-qubit instance suffices. -/
theorem sign_counterexample (hC : 0 ≤ C) :
    ∃ η > (0:ℝ), ∀ t : ℝ, 0 < t → t ≤ η →
      ∃ F, Effective (productStep t [pauliX,pauliZ]) F t ∧
        C*t^2 < ‖printed F pauliX pauliZ t‖ := by
  let xs := [pauliX,pauliZ]
  obtain ⟨hm,hb⟩ := sums_nonneg xs
  have ha : pauliX.IsHermitian := pauliX_conjTranspose
  have hz : pauliZ.IsHermitian := pauliZ_conjTranspose
  have hl : HermitianLayers xs := by
    intro X hX
    simp [xs] at hX
    rcases hX with rfl|rfl <;> assumption
  refine ⟨min (1/(10*(1+mass xs))) (1/(1+8*mass xs*budget xs+C)),
    lt_min (by positivity) (by positivity),?_⟩
  intro t ht hu
  have h₁ := (le_div_iff₀ (by positivity)).mp (hu.trans (min_le_left _ _))
  have h₂ := (le_div_iff₀ (by positivity)).mp (hu.trans (min_le_right _ _))
  have hm' : t*mass xs ≤ 1/10 := by linarith only [h₁,ht]
  obtain ⟨F,hf⟩ := effective_exists (product_step_unitary t xs hl) ht
  refine ⟨F,hf,lt_of_lt_of_le ?_ (residual ha hz ht hm' hf)⟩
  rw [xz_norm]
  change C*t^2 < t*2-8*t^2*mass xs*budget xs
  linarith only [mul_le_mul_of_nonneg_right h₂ ht.le,ht,sq_nonneg t]

end Appendix

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
