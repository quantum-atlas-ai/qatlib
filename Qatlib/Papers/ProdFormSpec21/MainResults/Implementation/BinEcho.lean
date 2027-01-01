/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.BinKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A signed second-order shift on a fixed one-qubit echo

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


namespace TrueBin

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
open Filter
variable {c d β φ : ℝ} {h₀ : ℕ}


/-- A single fixed scale for a list of eighteen real one-site Hermitian contractions. -/
def cost := mass (echoList 8) + budget (echoList 8)

/-- Both physical budgets are bounded by a single strictly positive number. -/
theorem cost_bounds :
    8 ≤ cost ∧ mass (echoList 8) ≤ cost ∧ budget (echoList 8) ≤ cost := by
  have ha := (sums_nonneg (echoList 8)).2
  unfold cost
  rw [echo_mass]
  norm_num
  constructor <;> linarith

/-- An upper bound on every effective energy places the matched energy
on the lower side of the true top level. -/
theorem below {F : Matrix (Fin 2) (Fin 2) ℂ} (hδ : 0 < δ) (hs : δ*cost ≤ 1/10)
    (hf : Effective (productStep δ (echoList 8)) F δ)
    {f : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2))} {r : Fin 2 → ℝ}
    (hr : Energies F f r) (j : Fin 2) : δ^2 ≤ 1-r j := by
  have hh : ((8:ℕ):ℝ)*δ ≤ 1 := by
    norm_num
    linarith only [hs,mul_le_mul_of_nonneg_right cost_bounds.1 hδ.le]
  have hu := echo_loss hδ hh
  norm_num at hu
  have hw : ‖productStep δ (echoList 8)-1‖ ≤ δ := by
    linarith only [hu,show 0 ≤ δ^3 by positivity]
  have hx := principal_chord_bound hf hδ hw hr j
  apply le_of_mul_le_mul_left _ hδ
  linarith only [hu,hx,mul_le_mul_of_nonneg_left (le_abs_self (r j)) hδ.le,
    show 0 ≤ δ^3 by positivity]

/-- Matched shift and mismatch weights for the same actual circuit and eigenvector. -/
theorem echo_data {F : Matrix (Fin 2) (Fin 2) ℂ} (hδ : 0 < δ) (hs : δ*cost ≤ 1/10)
    (hf : Effective (productStep δ (echoList 8)) F δ)
    {f : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2))} {r : Fin 2 → ℝ}
    (hr : Energies F f r) :
    ∃ j, δ^2 ≤ 1-r j ∧ 1-r j ≤ 10*(δ*cost)^2 ∧
      1-‖⟪f j,computational 0⟫_ℂ‖^2 ≤ (δ*cost)^2 := by
  have hp := (echo_layers 8).1
  have he : Energies (echoList 8).sum computational zEnergy := by
    rw [echo_sum]; exact z_energies
  have hm := (mul_le_mul_of_nonneg_left cost_bounds.2.1 hδ.le).trans hs
  have hb := mul_le_mul_of_nonneg_left cost_bounds.2.2 hδ.le
  have hn : ‖(echoList 8).sum-F‖ ≤ δ*cost := by
    rw [norm_sub_rev]
    exact (generator_difference hp hδ hm hf).trans hb
  obtain ⟨j,hj,_⟩ := matched he hr (by norm_num) z_energy_gap (by linarith only [hs,hn])
  refine ⟨j,below hδ hs hf hr j,?_,?_⟩
  · have h := matched_bound hp hδ hm he (by norm_num) z_energy_gap
      (by linarith only [hs,hb]) hf hr (echo_cancels 8) hj
    have h₁ := mul_le_mul cost_bounds.2.1 cost_bounds.2.2 (sums_nonneg _).2
      (by linarith only [cost_bounds.1])
    have h₂ := pow_le_pow_left₀ (sums_nonneg _).2 cost_bounds.2.2 2
    rw [show zEnergy 0 = 1 by simp [zEnergy]] at h
    linarith only [h,neg_le_abs (r j-1),mul_le_mul_of_nonneg_left h₁ (sq_nonneg δ),
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg δ)]
  have hw := nearby_remainder he (by norm_num) z_energy_gap (f.orthonormal.1 j) (hr j) hj
  rw [norm_inner_symm,fidelity_identity (computational.orthonormal.1 0) (f.orthonormal.1 j)]
  exact pow_le_pow_left₀ (norm_nonneg _) (by linarith only [hw,hn]) 2

end TrueBin

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
