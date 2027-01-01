/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.QubitExamples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The role of nondegeneracy in the real-layer hypothesis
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

/-- The real example has a nonzero ordered correction even
though the total Hamiltonian vanishes. -/
theorem real_leading_formula :
    leading realExample = (-(2*Complex.I)) • pauliY := by
  rw [realExample,three_leading,pfComm,pfComm,pauliX_mul_pauliZ,pauliZ_mul_pauliX,
    mul_zero,zero_mul,sub_zero,add_zero,← sub_smul]
  congr 1
  ring

/-- Some normalized eigenvector of the degenerate target
has a nonzero first diagonal term. The vector is chosen on
a Y eigenline, where the expectation is explicit. -/
theorem degenerate_diagonal :
    ∃ v : EuclideanSpace ℂ (Fin 2), ‖v‖ = 1 ∧ act realExample.sum v = 0 ∧
      ‖⟪v,act (leading realExample) v⟫_ℂ‖ = 2 := by
  have hh : pauliY.IsHermitian := pauliY_conjTranspose
  let v := hh.eigenvectorBasis 0
  have hv : ‖v‖ = 1 := hh.eigenvectorBasis.orthonormal.1 0
  have he : act pauliY v = (hh.eigenvalues 0:ℂ) • v := hermitian_basis hh 0
  have hn := act_unitary pauliY_unitary v
  rw [he,norm_smul,hv,mul_one] at hn
  refine ⟨v,hv,by rw [real_example_data.2.1,map_zero];rfl,?_⟩
  rw [real_leading_formula,map_smul,_root_.smul_apply,he,inner_smul_right,inner_smul_right,
    self_overlap hv,mul_one,norm_mul,hn]
  norm_num

/-- If nondegeneracy is omitted, reality of the layers alone
does not guarantee (18) for every complex eigenvector.
The principal effective generator exhibits genuine linear
diagonal drift on a fixed normalized vector. -/
theorem degenerate_drift :
    ∃ v : EuclideanSpace ℂ (Fin 2), ‖v‖ = 1 ∧ act realExample.sum v = 0 ∧
      ∀ C : ℝ, 0 ≤ C → ∃ η > 0, ∀ t : ℝ, 0 < t → t ≤ η →
        ∃ F, Effective (productStep t realExample) F t ∧
          C*t^2 < ‖⟪v,act (F-realExample.sum) v⟫_ℂ‖ := by
  obtain ⟨v,hv,he,hc⟩ := degenerate_diagonal
  exact ⟨v,hv,he,fun _ hh => drift_not_quadratic real_example_data.1 hv hc hh⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
