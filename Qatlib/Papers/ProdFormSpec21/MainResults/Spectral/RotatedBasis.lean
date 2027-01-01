/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Coherence
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.QubitExamples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A computational basis and its physical unitary rotations
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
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
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath.QubitPauli

/-- The action of a unitary as a linear isometric
equivalence of the state space. -/
def actionEquiv (hu : U ∈ unitaryGroup (Fin D) ℂ) :
    EuclideanSpace ℂ (Fin D) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin D) where
  toLinearEquiv := {
    (act U).toLinearMap with
    invFun := act Uᴴ
    left_inv := by
      intro v
      change act Uᴴ (act U v) = v
      rw [← act_mul,show Uᴴ*U = 1 from mem_unitaryGroup_iff'.mp hu,act_one]
    right_inv := by
      intro v
      change act U (act Uᴴ v) = v
      rw [← act_mul,show U*Uᴴ = 1 from mem_unitaryGroup_iff.mp hu,act_one] }
  norm_map' := act_unitary hu

/-- The two computational basis states. -/
def computational := EuclideanSpace.basisFun (Fin 2) ℂ

/-- The energy labels of Z in the computational basis. -/
def zEnergy (i : Fin 2) : ℝ := if i = 0 then 1 else -1

/-- Both eigenpairs in the reference register. -/
theorem z_energies : Energies pauliZ computational zEnergy := by
  intro j
  apply WithLp.ofLp_injective 2
  change pauliZ *ᵥ (computational j).ofLp = (zEnergy j:ℂ) • (computational j).ofLp
  funext i
  fin_cases i <;> fin_cases j <;> simp [computational,pauliZ,zEnergy,EuclideanSpace.basisFun_apply,
    PiLp.single_apply,mulVec,dotProduct]

/-- The positive Z energy is isolated by a gap of two. -/
theorem z_energy_gap : EnergyGap zEnergy {0} 2 := by
  intro j hj i hi
  have hj' := Finset.mem_singleton.mp hj
  have hi' := mt Finset.mem_singleton.mpr hi
  norm_num [zEnergy,hj',hi']

/-- Eigenlines of X can be written as the sum and
difference of the two computational states. -/
theorem x_interchange :
    act pauliX (computational 0) = computational 1 ∧
    act pauliX (computational 1) = computational 0 := by
  constructor <;> apply WithLp.ofLp_injective 2
  · change pauliX *ᵥ (computational 0).ofLp = (computational 1).ofLp
    funext i
    fin_cases i <;> simp [computational,pauliX,EuclideanSpace.basisFun_apply,
      PiLp.single_apply,mulVec,dotProduct]
  change pauliX *ᵥ (computational 1).ofLp = (computational 0).ofLp
  funext i
  fin_cases i <;> simp [computational,pauliX,EuclideanSpace.basisFun_apply,
    PiLp.single_apply,mulVec,dotProduct]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
