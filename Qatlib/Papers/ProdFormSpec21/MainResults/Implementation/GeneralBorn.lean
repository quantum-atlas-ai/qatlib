/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.GeneralEvent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Probability in a short true-phase window for the full QPE circuit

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


/-- The entire near spectral mass contributes, even if it is spread over many
effective eigenvalues and multiple output bins. -/
theorem weighted (hr : Energies G f r) (hm : 2 < m) (ht : 0 < t)
    (v : EuclideanSpace ℂ (Fin D)) (E ε : ℝ) :
    (∑ i ∈ near r E t ε, ‖⟪f i,v⟫_ℂ‖^2)*(4/Real.pi^2) ≤
      MarginalProbLeft (qpeOutput m (HamiltonianEvolution G t) v.ofLp) (window m E t ε) := by
  rw [marginal,Finset.sum_mul]
  simp_rw [phase_marginal hr t v (by omega : 0 < m)]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (near r E t ε))
    (fun _ _ _ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  exact Finset.sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left (kernel hm ht (Finset.mem_filter.mp hj).2) (sq_nonneg _)

/-- The probability bound depends only on the perturbation relative to the requested
angular precision, with no assumptions on gaps or multiplicities. -/
theorem success (he : Energies F e u) (hr : Energies G f r)
    (hm : 2 < m) (ht : 0 < t) (hε : 0 < ε) (hb : t*‖F-G‖ ≤ ε/10) (i : Fin D) :
    99/100*(4/Real.pi^2) ≤
      MarginalProbLeft (qpeOutput m (HamiltonianEvolution G t) (e i).ofLp)
        (window m (u i) t ε) :=
  (mul_le_mul_of_nonneg_right (concentration he hr i ht hε hb) (by positivity)).trans
    (weighted hr hm ht (e i) _ _)

/-- A complete traversal of the threshold circuit preserves every finite bin event. -/
theorem compiled (hl : HermitianLayers xs) (hm : 0 < m) (δ : ℝ) (L : ℕ)
    (v : QState (Fin D)) (S : Finset (Fin m)) :
    MarginalProbLeft (Run 1 (fullWord m δ xs L)
      (TensorState (Ket (⟨0,hm⟩ : Fin m)) (TensorState (Ket false) v))) S =
      MarginalProbLeft (qpeOutput m (productStep δ xs ^ L) v) S := by
  rw [(full_word_spec hm hl δ L v).2.2.2,marginal,marginal]
  exact Finset.sum_congr rfl fun _ _ => flag_marginal _ _

end GeneralQPE

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
