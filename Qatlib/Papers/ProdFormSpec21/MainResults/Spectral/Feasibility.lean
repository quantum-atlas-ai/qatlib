/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.LayerStep
public import Qatlib.Papers.ProdFormSpec21.MainResults.SourceCorollary3
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The physical feasibility condition in Corollary 3
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace


/-- The commutator measured in Proposition 1 is bounded by
twice the initial norm times the endpoint difference. -/
theorem endpoint_comm (F G : Matrix (Fin D) (Fin D) ℂ) :
    ‖pfComm F G‖ ≤ 2*‖F‖*‖F-G‖ := by
  have he : pfComm F G = F*(G-F) - (G-F)*F := by unfold pfComm;noncomm_ring
  rw [he,norm_sub_rev F]
  exact (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq
    (by ring))

/-- If the endpoint Hamiltonians differ, the printed
feasibility inequality of Corollary 3 is strictly reversed. -/
theorem infeasible (h : F ≠ G) :
    3*‖pfComm F G‖ < (8*‖F‖ + 12*‖F-G‖)*‖F-G‖ := by
  have hp : 0 < ‖F-G‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  linarith only [endpoint_comm F G,sq_pos_of_pos hp,mul_nonneg (norm_nonneg F) hp.le]

/-- The exact printed side condition holds precisely on
identical endpoints. In particular the denominator of the
purported time then vanishes. -/
theorem feasibility_iff (F G : Matrix (Fin D) (Fin D) ℂ) :
    (8*‖F‖ + 12*‖F-G‖)*‖F-G‖ ≤ 3*‖pfComm F G‖ ↔ F = G := by
  constructor
  · exact fun hi => Classical.byContradiction (fun h => (infeasible h).not_ge hi)
  rintro rfl
  simp [pfComm]

/-- The paper's scalar formula totalizes to zero on the
only inputs meeting the printed feasibility test. The
ordinary real quotient is undefined there. -/
theorem zero_denominator (M : ℝ)
    (h : (8*‖F‖ + 12*‖F-G‖)*‖F-G‖ ≤ 3*‖pfComm F G‖) :
    ‖F-G‖ = 0 ∧ ‖pfComm F G‖ = 0 ∧ criticalT ‖F-G‖ ‖pfComm F G‖ M = 0 := by
  obtain rfl := (feasibility_iff F G).mp h
  simp [criticalT,pfComm]

/-- For positive commutator and depth, the unconstrained
scalar optimum violates the strict small-step condition in
Proposition 1. The violation is strict even at its boundary. -/
theorem critical_outside {M : ℝ} (hm : 0 < M) (hc : 0 < ‖pfComm F G‖) :
    M/4 < (‖F‖ + 3*‖F-G‖/2)*criticalT ‖F-G‖ ‖pfComm F G‖ M := by
  have h : F ≠ G := by intro h;subst G;simp [pfComm] at hc
  rw [criticalT,← mul_div_assoc,lt_div_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_left (infeasible h) hm]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
