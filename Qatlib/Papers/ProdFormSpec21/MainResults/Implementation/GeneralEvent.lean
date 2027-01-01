/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.GeneralMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A window of output bins from the full spectral distribution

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


/-- All bins within a half mesh plus the allowed angular bias from the true phase. -/
def window (m : ℕ) (E t ε : ℝ) := Finset.univ.filter fun a : Fin m =>
  bhmt11CircleDist ((a.val:ℝ)/m) (turns (-t*E)) < 1/(2*(m:ℝ)) + ε/(2*Real.pi)

/-- Additivity of the left marginal on a finite set of output labels. -/
theorem marginal {J : Type*} [Fintype J] [DecidableEq J] (v : QState (Fin m × J))
    (S : Finset (Fin m)) :
    MarginalProbLeft v S = ∑ a ∈ S, MarginalProbLeft v {a} := by
  simp only [MarginalProbLeft,MeasureProb,Finset.sum_product,Finset.sum_singleton]

/-- For every energy in the near set the whole window contains at least the
usual nearest-bin mass of its own spectral kernel. -/
theorem kernel (hm : 2 < m) (ht : 0 < t) (hb : t*|x-E| < ε) :
    4/Real.pi^2 ≤ ∑ a ∈ window m E t ε, ‖qpeKernel m (turns (-t*x)) a‖^2 := by
  obtain ⟨a,ha,hp⟩ := phase_estimation_best_approx_success m (turns (-t*x)) hm
    (Int.fract_nonneg _) (Int.fract_lt_one _)
  have ho : a ∈ window m E t ε := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,(readout_transfer _ (-t*x) _).trans_lt ?_⟩
    have hh : |-t*E - -t*x| = t*|x-E| := by
      rw [← mul_sub,abs_mul,abs_neg,abs_of_pos ht,abs_sub_comm]
    exact add_lt_add_of_le_of_lt ha (div_lt_div_of_pos_right (hh.trans_lt hb) (by positivity))
  rw [← actual_kernel_bhmt m (by omega)] at hp
  exact hp.trans (Finset.single_le_sum (f:=fun b => ‖qpeKernel m (turns (-t*x)) b‖^2)
    (fun _ _ => sq_nonneg _) ho)

end GeneralQPE

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
