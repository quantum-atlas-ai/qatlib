/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reduced
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact spectral identities for a simple eigenvalue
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


/-- The operator shifted by an eigenvalue vanishes on the
tracked state and is invertible on the complementary band. -/
def Complement (A P R : Matrix (Fin D) (Fin D) ℂ) (g : ℝ) :=
  Projector P ∧ ‖P‖ ≤ 1 ∧ ‖R‖ ≤ 1/g ∧
    A*P = 0 ∧ P*A = 0 ∧ R*P = 0 ∧ P*R = 0 ∧
      R*A = 1-P ∧ A*R = 1-P

/-- The shifted matrix is diagonal in the original
orthonormal basis. -/
theorem Diagonalizes.shift (h : Diagonalizes U e r) (a : ℂ) :
    Diagonalizes (U-a•(1 : Matrix (Fin D) (Fin D) ℂ)) e (fun i => r i-a) := by
  intro i
  rw [act_sub,h i,map_smul,_root_.smul_apply,act_one,sub_smul]

/-- The product of jointly diagonalized matrices has
the pointwise product of their labels. -/
theorem Diagonalizes.product (ha : Diagonalizes U e r) (hb : Diagonalizes V e d) :
    Diagonalizes (U*V) e (fun j => r j*d j) := by
  intro j
  rw [act_mul,hb j,map_smul,ha j,← mul_smul,mul_comm]

/-- A diagonalized matrix whose selected label vanishes
annihilates the spectral line on both sides. -/
theorem Diagonalizes.annihilates (ha : Diagonalizes U e r) (hz : r i = 0) :
    U*region e {i} = 0 ∧ region e {i}*U = 0 := by
  rw [← ha.commutes]
  suffices h : U*region e {i} = 0 from ⟨h,h⟩
  apply matrix_ext e
  intro j
  rw [act_mul,region_basis,map_zero]
  by_cases h : j = i
  · simp [h,ha i,hz]
  simp [h]

/-- The reduced resolvent constructed from the spectral
basis supplies all inverse identities and both norm bounds. -/
theorem complement_data (hu : Diagonalizes U e r)
    (hg : 0 < g) (hs : Separated r {i} g) :
    Complement (U-r i•(1 : Matrix (Fin D) (Fin D) ℂ))
      (region e {i}) (reduced e r i) g := by
  have ha := hu.shift (r i)
  have hr := multiplier_action e (fun j => (r j-r i)⁻¹)
  have hL := ha.annihilates (i := i) (by simp)
  have hR := hr.annihilates (i := i) (by simp)
  have hn (j : Fin D) (hj : j ≠ i) : r j-r i ≠ 0 :=
    norm_pos_iff.mp (hg.trans_le (hs i (Finset.mem_singleton_self _) j (by simpa using hj)))
  refine ⟨region_projector _ _,region_contracts _ _,reduced_bound e hg hs,
    hL.1,hL.2,hR.1,hR.2,?_,?_⟩
  · apply matrix_ext e
    intro j
    rw [reduced,hr.product ha j,act_sub,act_one,region_basis]
    by_cases hj : j = i
    · simp [hj]
    simp [hj,hn j hj]
  apply matrix_ext e
  intro j
  rw [reduced,ha.product hr j,act_sub,act_one,region_basis]
  by_cases hj : j = i
  · simp [hj]
  simp [hj,hn j hj]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
