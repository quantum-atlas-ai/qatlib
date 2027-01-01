/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.MeshSweep
public import Qatlib.Papers.ProdFormSpec21.MainResults.SourceProposition1
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite discrete adiabatic bound with the scale of Proposition 1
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
variable {Y₀ P₁ R₁ : ℕ → Matrix (Fin D) (Fin D) ℂ} {b₀ : ℕ → ℂ}


/-- Removing the endpoint corrections from a transported
frame costs the sum of the two endpoint discrepancies. -/
theorem drop_corrections (hu : U ∈ unitaryGroup (Fin D) ℂ)
    (hp : ‖X-P‖ ≤ x) (hq : ‖Y-Q‖ ≤ x) (hh : ‖Y*U-U*X‖ ≤ y) :
    adiabaticError U P Q ≤ x+y+x := by
  have he : U*P-Q*U = U*(P-X) - (Y*U-U*X) + (Y-Q)*U := by noncomm_ring
  have hu' : U*Uᴴ = 1 := mem_unitaryGroup_iff.mp hu
  have hj : U*P*Uᴴ-Q = (U*P-Q*U)*Uᴴ := by
    rw [sub_mul,Matrix.mul_assoc Q,hu',mul_one]
  have hv : Uᴴ ∈ unitaryGroup (Fin D) ℂ := by
    rw [mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose,conjTranspose_conjTranspose]
    exact hu'
  rw [adiabaticError,hj,CStarRing.norm_mul_mem_unitary _ hv,he]
  refine (norm_add_le _ _).trans ?_
  rw [CStarRing.norm_mul_mem_unitary _ hu]
  refine add_le_add ((norm_sub_le _ _).trans ?_) hq
  rw [CStarRing.norm_mem_unitary_mul _ hu,norm_sub_rev P]
  exact add_le_add hp hh

/-- A finite discrete adiabatic estimate using only the
right-endpoint matrices, simple phase gaps and mesh
variations. There is no continuous-evolution error term. -/
theorem MeshData.discrete (h : MeshData Y₀ P₁ R₁ b₀ M g α) (hm : 0 < M)
    (hg : 0 < g) (hg' : g ≤ 1) :
    adiabaticError (sweep Y₀ M) (P₁ 0) (P₁ M) ≤ 16*α/g + M*(432*α^2/g) := by
  have hu := sweep_unitary (n := M) (fun k hk => (h.1 k hk).1)
  exact (drop_corrections hu (h.frame_close hm hg (Nat.zero_le _))
    (h.frame_close hm hg le_rfl) (h.frame_transport hg hg' le_rfl)).trans_eq (by ring)

/-- The dimensionless first-difference parameter chosen
for a digital interpolation with endpoint distance x. -/
def meshSize (M : ℕ) (x gap : ℝ) := 12*x/(M*gap)

/-- In the large-distance regime the two terms of the
discrete estimate are bounded on the scale of the first
summand of (35), uniformly in the discretization number. -/
theorem mesh_scale (hm : 0 < M) (ht : 0 < t) (hg : 0 < gap) (hx : gap ≤ x) :
    let α := meshSize M x gap
    let g := t/M*gap/2
    16*α/g + M*(432*α^2/g) ≤ 124800*x^2/(t*gap^3) := by
  dsimp only [meshSize]
  have hx' := hg.trans_le hx
  calc
    _ = (384*x*gap + 124416*x^2)/(t*gap^3) := by field_simp;ring
    _ ≤ _ := div_le_div_of_nonneg_right (by
        linarith only [mul_le_mul_of_nonneg_left hx hx'.le]) (by positivity)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
