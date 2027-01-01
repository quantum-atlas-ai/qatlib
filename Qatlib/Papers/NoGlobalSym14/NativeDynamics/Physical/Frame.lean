/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Cells
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An orthogonal basis for the uniform unmarked direction

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix ScalarModels

namespace Cells

variable {N k l m b x y z r γ : ℝ}

/-- Change of basis acting on the normalized marked, neighbor and
nonneighbor columns. -/
def frame (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1,0,0;0,x/z,y/z;0,y/z,-x/z]

/-- The basis change is an involution. -/
theorem involution (hz : 0 < z) (he : x^2+y^2 = z^2) :
    frame x y z * frame x y z = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frame,Matrix.mul_apply,Fin.sum_univ_three]
  all_goals field_simp
  all_goals first | ring1 | linarith only [he]

/-- The source matrix is symmetric including the negative last entry. -/
theorem transpose (x y z : ℝ) : (frame x y z)ᵀ = frame x y z := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The actual orthogonal transformation on the three cells. The
nonneighbor population is b, hence k+b is the unmarked population. -/
def rotate (k b : ℝ) := frame (Real.sqrt k) (Real.sqrt b) (Real.sqrt (k+b))

/-- Orthonormality of w,r,e₃ and both inverse identities in Eq. (5). -/
theorem orthogonal (hk : 0 < k) (hb : 0 < b) :
    (rotate k b)ᵀ * rotate k b = 1 ∧ (rotate k b)⁻¹ = (rotate k b)ᵀ := by
  unfold rotate
  rw [transpose]
  have he : (Real.sqrt k)^2+(Real.sqrt b)^2 = (Real.sqrt (k+b))^2 := by
    rw [Real.sq_sqrt hk.le,Real.sq_sqrt hb.le,Real.sq_sqrt (by positivity)]
  have hr := involution (by positivity) he
  exact ⟨hr,Matrix.inv_eq_left_inv hr⟩

/-- The first new direction is the mark and r is constant on the
unmarked cells after division by their respective square roots. -/
theorem rest (hk : 0 < k) (hb : 0 < b) :
    rotate k b 0 0 = 1 ∧ rotate k b 0 1 = 0 ∧
    rotate k b 1 1 / Real.sqrt k = 1/Real.sqrt (k+b) ∧
    rotate k b 2 1 / Real.sqrt b = 1/Real.sqrt (k+b) := by
  refine ⟨rfl,rfl,?_,?_⟩ <;> simp [rotate,frame] <;> field_simp

/-- Third orthonormal column, in the order and sign used by the source. -/
theorem third (k b : ℝ) : (fun i => rotate k b i 2) =
    ![0,Real.sqrt b/Real.sqrt (k+b),-Real.sqrt k/Real.sqrt (k+b)] := by
  funext i
  fin_cases i <;> rfl

end Cells

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
