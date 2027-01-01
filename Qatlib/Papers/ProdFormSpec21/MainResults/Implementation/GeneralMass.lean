/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Compiled
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.LemmaThree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Concentration of the spectral distribution without any gap hypothesis

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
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


namespace GeneralQPE

open PhaseCircuit
variable {U V P Q : Matrix (Fin D) (Fin D) ℂ}
variable {p q a b : ℂ} {w : EuclideanSpace ℂ (Fin D)}
variable {f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {r : Fin D → ℝ} {z : ℝ} {xs : List (Matrix (Fin D) (Fin D) ℂ)}
open Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.AmplitudeCore.PhaseEstimation
open Qatlib.Papers.QAlgorithms97.MainResults.PhaseEstimation
open Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Concepts.SpectralFilter.PhaseReadout
variable {K C R : ℝ}


/-- Effective eigenlines near the target in energy, measured in radians over the full time. -/
def near (r : Fin D → ℝ) (E t ε : ℝ) :=
  Finset.univ.filter fun j => t*|r j-E| < ε

/-- The second moment of all energy differences is controlled by the generator error.
Both eigenvalue lists may have degeneracies. -/
theorem moment (he : Energies F e u) (hr : Energies G f r) (i : Fin D) :
    ∑ j, |r j-u i|^2*‖⟪f j,e i⟫_ℂ‖^2 ≤ ‖F-G‖^2 := by
  have hh := act_le (G-F) (e i)
  rw [e.orthonormal.1,mul_one,norm_sub_rev G] at hh
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) hh 2)
  rw [← f.sum_sq_norm_inner_right]
  refine Finset.sum_le_sum (fun j _ => le_of_eq ?_)
  have hd : Diagonalizes G f (fun j => (r j:ℂ)) := hr
  rw [act_sub,he i,inner_sub_right,hd.coeff,inner_smul_right,← sub_mul,norm_mul,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,mul_pow]

/-- At least 99 per cent of the spectral mass is near the input energy when
the phase-scaled generator error is at most one tenth of the tolerance. -/
theorem concentration (he : Energies F e u) (hr : Energies G f r) (i : Fin D)
    (ht : 0 < t) (hε : 0 < ε) (hb : t*‖F-G‖ ≤ ε/10) :
    99/100 ≤ ∑ j ∈ near r (u i) t ε, ‖⟪f j,e i⟫_ℂ‖^2 := by
  let S := near r (u i) t ε
  let p := fun j => ‖⟪f j,e i⟫_ℂ‖^2
  have hw : ∑ j, p j = 1 := by
    unfold p
    rw [f.sum_sq_norm_inner_right,e.orthonormal.1,one_pow]
  have ho : ε^2 * (∑ j ∈ Sᶜ, p j) ≤ ε^2/100 := by
    have hu : ε^2 * (∑ j ∈ Sᶜ, p j) ≤ t^2 * (∑ j, |r j-u i|^2*p j) := by
      rw [Finset.mul_sum,Finset.mul_sum]
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Sᶜ)
        (fun j _ _ => by unfold p; positivity))
      refine Finset.sum_le_sum fun j hj => ?_
      have ha : ε ≤ t*|r j-u i| := le_of_not_gt (fun h =>
        (Finset.mem_compl.mp hj) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
      rw [← mul_assoc,← mul_pow t]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε.le ha 2) (sq_nonneg _)
    have hd := hu.trans (mul_le_mul_of_nonneg_left (moment he hr i) (sq_nonneg t))
    rw [← mul_pow] at hd
    exact hd.trans ((pow_le_pow_left₀ (by positivity) hb 2).trans_eq (by ring))
  have hs : (∑ j ∈ S, p j) + (∑ j ∈ Sᶜ, p j) = 1 :=
    (Finset.sum_add_sum_compl S p).trans hw
  change 99/100 ≤ ∑ j ∈ S, p j
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hε)
  linarith only [ho,congrArg (fun a => ε^2*a) hs]

end GeneralQPE

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
