/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.RotatedBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A physical three-layer product preserving every energy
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

/-- Three real Hermitian layers whose sum is exactly Z.
The outer two form a unitary conjugation at every step. -/
def conjugateList := [pauliX,pauliZ,-pauliX]

/-- The layers define a first-order product for an
isolated two-level Hamiltonian. -/
theorem conjugate_layers :
    HermitianLayers conjugateList ∧ conjugateList.sum = pauliZ := by
  have hx : pauliX.IsHermitian := pauliX_conjTranspose
  have hz : pauliZ.IsHermitian := pauliZ_conjTranspose
  constructor
  · intro A ha
    simp only [conjugateList,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · exact hx
    · exact hz
    exact hx.neg
  simp [conjugateList]

/-- The outer X pulses rotate the two energy eigenvectors. -/
def conjugateBasis (δ : ℝ) := computational.map (actionEquiv
  (hamiltonianEvolution_unitary (show pauliX.IsHermitian from pauliX_conjTranspose) δ))

/-- A Hermitian generator with this rotated basis and the
unchanged, simple spectrum +1 and −1. -/
def conjugateGenerator (δ : ℝ) := assemble (conjugateBasis δ) zEnergy

/-- Negating a Hamiltonian reverses every pulse exactly. -/
theorem negative_generator (F : Matrix (Fin D) (Fin D) ℂ) (δ : ℝ) :
    HamiltonianEvolution (-F) δ = HamiltonianEvolution F (-δ) := by
  rw [HamiltonianEvolution,HamiltonianEvolution,Complex.ofReal_neg,mul_neg,neg_smul,smul_neg]

/-- The actual three-layer product has exactly the
unperturbed pair of phases in its rotated basis. -/
theorem conjugate_action (δ : ℝ) :
    Diagonalizes (productStep δ conjugateList) (conjugateBasis δ) (phases zEnergy δ) := by
  intro i
  have he : productStep δ conjugateList =
      HamiltonianEvolution pauliX δ *
      (HamiltonianEvolution pauliZ δ * HamiltonianEvolution pauliX (-δ)) := by
    simp [conjugateList,productStep,negative_generator]
  have hb : conjugateBasis δ i = act (HamiltonianEvolution pauliX δ) (computational i) := rfl
  rw [he,hb,act_mul,act_mul,← act_mul (HamiltonianEvolution pauliX (-δ)),
    hamiltonianEvolution_neg,act_one,eigenphase (z_energies i),map_smul]
  rfl

/-- Signed angles strictly between −π and π give their
own principal phase arguments. -/
theorem phase_principal (h : |x| < Real.pi) : (phase x).arg = x := by
  rw [phase,mul_comm Complex.I,Complex.arg_exp_mul_I,toIocMod_eq_iff]
  exact ⟨⟨(abs_lt.mp h).1,by linarith only [(abs_lt.mp h).2]⟩,0,by simp⟩

/-- Even with the principal branch required, the effective
Hamiltonian of this product has zero energy shifts for all
sufficiently small positive times. -/
theorem conjugate_effective (hδ : 0 < δ) (hπ : δ < Real.pi) :
    Effective (productStep δ conjugateList) (conjugateGenerator δ) δ ∧
      Energies (conjugateGenerator δ) (conjugateBasis δ) zEnergy := by
  have he := assembled_energies (conjugateBasis δ) zEnergy
  refine ⟨⟨assembled_hermitian _ _,reconstructed (conjugate_action δ),_,_,he,?_⟩,he⟩
  intro i
  symm
  apply phase_principal
  rw [abs_mul,abs_neg,abs_of_pos hδ]
  unfold zEnergy
  split <;> simpa using hπ

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
