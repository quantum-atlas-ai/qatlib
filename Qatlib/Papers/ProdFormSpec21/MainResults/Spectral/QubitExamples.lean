/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ThreeLayers
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.LinearDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An actual linear diagonal drift on a physical qubit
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
variable {xs ys : List (Matrix (Fin D) (Fin D) ℂ)}
open Qatlib.Foundations.PureStateMath.QubitPauli

/-- The first computational basis vector of the example. -/
def first : EuclideanSpace ℂ (Fin 2) := BornBridge.toEuclidean_fromVec (Ket 0)

/-- The computational vector is normalized. -/
theorem first_unit : ‖first‖ = 1 :=
  (BornBridge.normalized_iff_norm_toEuclidean_fromVec _).mp (normalized_ket _)

/-- It is an eigenvector of the nondegenerate diagonal target. -/
theorem first_energy : act pauliZ first = first := by
  apply WithLp.ofLp_injective 2
  change pauliZ *ᵥ Ket 0 = Ket 0
  funext i
  fin_cases i <;> simp [mulVec,dotProduct,pauliZ,Qatlib.Foundations.PureStateMath.Ket]

/-- The normalized state sees the nonzero first diagonal
term claimed in the source, despite the off-diagonal sign
error in the illustrative display. -/
theorem complex_diagonal :
    ⟪first,act (leading (three pauliX pauliY pauliZ)) first⟫_ℂ = 2*Complex.I := by
  have he : act pauliZ first = ((1:ℝ):ℂ) • first := by rw [first_energy,Complex.ofReal_one,one_smul]
  have hc := total_cancellation (show pauliZ.IsHermitian from pauliZ_conjTranspose)
    he (pauliX+pauliY)
  rw [three_leading,xy_bracket,map_add,_root_.add_apply,inner_add_right,hc,add_zero,
    map_smul,_root_.smul_apply,first_energy,inner_smul_right,self_overlap first_unit,mul_one]

/-- The actual principal effective energy expectation of
the Pauli example cannot have a quadratic bound. -/
theorem complex_drift (hC : 0 ≤ x) :
    ∃ η > 0, ∀ t : ℝ, 0 < t → t ≤ η →
      ∃ F, Effective (productStep t (three pauliX pauliY pauliZ)) F t ∧
        x*t^2 < ‖⟪first,act (F-pauliZ) first⟫_ℂ‖ := by
  have hl := three_physical (show pauliX.IsHermitian from pauliX_conjTranspose)
    (show pauliY.IsHermitian from pauliY_conjTranspose)
    (show pauliZ.IsHermitian from pauliZ_conjTranspose)
  have hh := drift_not_quadratic hl first_unit (by rw [complex_diagonal];norm_num) hC
  rwa [three_sum] at hh

/-- Three real symmetric layers summing to zero. The complete
spectrum of the target is degenerate. -/
def realExample := three pauliX pauliZ 0

/-- Both the reality and the physical hypotheses hold in the
degenerate example. -/
theorem real_example_data :
    HermitianLayers realExample ∧ realExample.sum = 0 ∧
      ∀ A ∈ realExample, A.IsSymm := by
  have hx : pauliX.IsSymm := by
    apply IsSymm.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have hz : pauliZ.IsSymm := by
    apply IsSymm.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨three_physical (show pauliX.IsHermitian from pauliX_conjTranspose)
    (show pauliZ.IsHermitian from pauliZ_conjTranspose) isHermitian_zero,three_sum _ _ _,?_⟩
  intro A ha
  simp only [realExample,three,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact hx
  · exact hz
  exact (isSymm_zero.sub hx).sub hz

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
