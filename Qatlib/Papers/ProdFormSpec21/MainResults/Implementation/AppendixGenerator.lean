/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Isospectral
public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialBranch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A commuting test of the logarithm on page fourteen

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


/-- The auxiliary product whose Hermitian generator is denoted by G in Appendix F. -/
def auxiliary (F G : Matrix (Fin D) (Fin D) ℂ) (s t : ℝ) :=
  HamiltonianEvolution F (-(s*t)) * HamiltonianEvolution G (s*t)

/-- At a zero initial endpoint, G at s=1 is exactly the second endpoint for short times. -/
theorem auxiliary_z (ht : 0 < t) (hb : t < 1/4) :
    Effective (auxiliary 0 pauliZ 1 t) pauliZ t := by
  refine ⟨pauliZ_conjTranspose,?_,computational,zEnergy,z_energies,?_⟩
  · simp [auxiliary,HamiltonianEvolution]
  intro i
  symm
  apply phase_principal
  unfold zEnergy
  split <;> rw [abs_mul,abs_neg,abs_of_pos ht] <;> norm_num <;> linarith [Real.pi_gt_three]

/-- The leading expression printed for G is the logarithm in this commuting test,
where every higher commutator is zero. The generator and logarithm have distinct norms. -/
theorem missing_factor (ht : 0 < t) (hb : t < 1/4) :
    let W := auxiliary 0 pauliZ 1 t
    let X := (Complex.I*(t:ℂ)) • ((0:Matrix (Fin 2) (Fin 2) ℂ)-pauliZ)
    Commute (0:Matrix (Fin 2) (Fin 2) ℂ) pauliZ ∧
    Effective W pauliZ t ∧ Radial.logarithm W = X ∧ X ≠ pauliZ := by
  intro W X
  have he := auxiliary_z ht hb
  have hn : ‖pauliZ‖ = 1 := CStarRing.norm_of_mem_unitary QubitPauli.pauliZ_unitary
  have hW : ‖W-1‖ < 1/4 := by
    unfold W
    rw [← he.2.1]
    exact (identity_distance he.1 ht.le).trans_lt (by rwa [hn,mul_one])
  have hx : X = t • rotate pauliZ := by
    unfold X
    ext i j
    simp only [zero_sub,rotate,Matrix.smul_apply,Matrix.neg_apply,Complex.real_smul,smul_eq_mul]
    ring
  refine ⟨Commute.zero_left _,he,(Radial.identifies he ht hW).trans hx.symm,?_⟩
  intro hc
  have hh : ‖X‖=1 := by rwa [hc]
  rw [hx,norm_smul,rotate_norm,Real.norm_eq_abs,abs_of_pos ht,hn,mul_one] at hh
  linarith

end Appendix

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
