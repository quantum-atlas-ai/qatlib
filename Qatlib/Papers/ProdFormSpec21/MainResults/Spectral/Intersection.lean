/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Planes
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Minimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Why the shared codimension-one argument is unnecessary
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}


/-- The difference has constant squared magnitude on every
vector, so the planes are close and meet only at zero. -/
theorem planes_square :
    (firstPlane-secondPlane)*(firstPlane-secondPlane) =
      (1/2:ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [firstPlane,secondPlane,Matrix.mul_apply,Fin.sum_univ_succ,one_apply]

/-- These projectors are strictly closer than one in the
operator norm used throughout the paper. -/
theorem planes_close : ‖firstPlane-secondPlane‖ < 1 := by
  have hh : ‖star (firstPlane-secondPlane) * (firstPlane-secondPlane)‖ =
      ‖firstPlane-secondPlane‖ * ‖firstPlane-secondPlane‖ := CStarRing.norm_star_mul_self
  rw [star_eq_conjTranspose,(first_facts.1.1.sub second_facts.1.1).eq,
    planes_square,norm_smul,norm_one,mul_one] at hh
  norm_num at hh
  nlinarith

/-- In dimension four there are two orthogonal projectors of
rank two whose difference has norm below one and whose ranges
have zero intersection. This disproves the codimension-one
shortcut preceding (46). The minimum formula still holds. -/
theorem planes_disjoint :
    Projector firstPlane ∧ Projector secondPlane ∧
    firstPlane.rank = 2 ∧ secondPlane.rank = 2 ∧
    ‖firstPlane-secondPlane‖ < 1 ∧
    ∀ v : QState (Fin 4), firstPlane *ᵥ v = v → secondPlane *ᵥ v = v → v = 0 := by
  refine ⟨first_facts.1,second_facts.1,first_facts.2,second_facts.2,planes_close,?_⟩
  intro v hv hw
  have hh := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A *ᵥ v) planes_square
  change ((firstPlane-secondPlane)*(firstPlane-secondPlane)) *ᵥ v =
    ((1/2:ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *ᵥ v at hh
  rw [← mulVec_mulVec,sub_mulVec firstPlane secondPlane v,hv,hw,sub_self,mulVec_zero,
    smul_mulVec,one_mulVec] at hh
  exact (smul_eq_zero.mp hh.symm).resolve_left (by norm_num)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
