/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.SpinEcho
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bounded terms and constant total Hamiltonian in the incidence test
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

/-- A list of bounded one-site terms with arbitrarily high
incidence. Its sum is the same matrix Z for every r. -/
def echoList (r : ℕ) :=
  List.replicate r pauliX ++ [(1/2:ℝ) • pauliZ] ++
    List.replicate r (-pauliX) ++ [(1/2:ℝ) • pauliZ]

/-- The sum does not see the two opposite X blocks. -/
theorem echo_sum (r : ℕ) : (echoList r).sum = pauliZ := by
  simp only [echoList,List.sum_append,List.sum_replicate,List.sum_singleton,smul_neg]
  rw [show ∀ A B : Matrix (Fin 2) (Fin 2) ℂ, A+B + -A + B = B+B by
    intros;abel,← add_smul]
  norm_num

/-- Each layer in the echo is a real Hermitian contraction. -/
theorem echo_layers (r : ℕ) :
    HermitianLayers (echoList r) ∧ (∀ F ∈ echoList r, F.IsSymm) ∧
    (∀ F ∈ echoList r, ‖F‖ ≤ 1) := by
  have hx : pauliX.IsHermitian := pauliX_conjTranspose
  have hz : pauliZ.IsHermitian := pauliZ_conjTranspose
  have hx' : pauliX.IsSymm := by apply IsSymm.ext;intro i j;fin_cases i <;> fin_cases j <;> rfl
  have hz' : pauliZ.IsSymm := by apply IsSymm.ext;intro i j;fin_cases i <;> fin_cases j <;> rfl
  have hh (F) (h : F ∈ echoList r) : F.IsHermitian ∧ F.IsSymm ∧ ‖F‖ ≤ 1 := by
    simp only [echoList,List.mem_append,List.mem_replicate,List.mem_singleton] at h
    rcases h with (((⟨_,rfl⟩|rfl)|⟨_,rfl⟩)|rfl)
    · exact ⟨hx,hx',l2_norm_unitary_le_one QubitPauli.pauliX_unitary⟩
    · exact ⟨hz.smul (show IsSelfAdjoint (1/2:ℝ) from rfl),hz'.smul _,by
        rw [norm_smul,CStarRing.norm_of_mem_unitary QubitPauli.pauliZ_unitary];norm_num⟩
    · exact ⟨hx.neg,hx'.neg,by rw [norm_neg];exact l2_norm_unitary_le_one QubitPauli.pauliX_unitary⟩
    exact ⟨hz.smul (show IsSelfAdjoint (1/2:ℝ) from rfl),hz'.smul _,by
      rw [norm_smul,CStarRing.norm_of_mem_unitary QubitPauli.pauliZ_unitary];norm_num⟩
  exact ⟨fun F h => (hh F h).1,fun F h => (hh F h).2.1,fun F h => (hh F h).2.2⟩

/-- The executed echo step, with each block of r single
X pulses combined into its exact total duration. -/
theorem echo_step (r : ℕ) (δ : ℝ) :
    productStep δ (echoList r) =
      HamiltonianEvolution pauliX (r*δ) * HamiltonianEvolution pauliZ (δ/2) *
        HamiltonianEvolution pauliX (-(r*δ)) * HamiltonianEvolution pauliZ (δ/2) := by
  simp only [productStep,echoList,List.map_append,List.prod_append,List.map_replicate,
    List.prod_replicate,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    pf_evolution_pow,negative_generator,mul_neg,scale_pulse,mul_one_div]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
