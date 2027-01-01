/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Frame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact conjugation in equation (5)

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix ScalarModels

namespace Cells

variable {N k l m b x y z r γ : ℝ}

/-- The adjacency part in the original three-cell system. -/
def shells (x k l m r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0,x,0;x,l,r;0,r,k-m]

/-- The adjacency after rotation to w,r,e₃. Here z²=N−1. -/
def transformed (x y z k l m : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0,k/z,x*y/z;
     k/z,k*(z^2-1)/z^2,-x*y/z^2;
     x*y/z,-x*y/z^2,((l-m)*z^2+k)/z^2]

/-- Multiplication using both balance equations, so neither square root
is assigned by a sign convention after squaring. -/
theorem transport (hz : 0 < z) (hk : x^2 = k) (hn : x^2+y^2 = z^2)
    (h₁ : r*x = m*y) (h₂ : r*y = x*(k-l-1)) :
    shells x k l m r * frame x y z = frame x y z * transformed x y z k l m := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shells,transformed,frame,Matrix.mul_apply,Fin.sum_univ_three]
  all_goals field_simp
  all_goals linarith only [hk,congrArg (fun a => x*a) hk,congrArg (fun a => y*a) hk,
    congrArg (fun a => x*a) hn,congrArg (fun a => z^2*a) h₁,congrArg (fun a => z^2*a) h₂]

/-- The marked projector in either of the two bases. -/
def central : Matrix (Fin 3) (Fin 3) ℝ := !![1,0,0;0,0,0;0,0,0]

/-- The first column stays fixed. -/
theorem central_comm (k b : ℝ) :
    central * rotate k b = rotate k b * central := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [central,rotate,frame,Matrix.mul_apply,Fin.sum_univ_three]

/-- Restoring all factors in the source's new Hamiltonian. -/
def rotated (k b l m γ : ℝ) :=
  (-γ) • transformed (Real.sqrt k) (Real.sqrt b) (Real.sqrt (k+b)) k l m - central

/-- Decomposition of (4) that includes the oracle when γ vanishes. -/
theorem normal_parts (k l m γ : ℝ) :
    normal k l m γ = (-γ) • shells (Real.sqrt k) k l m (link k l m) - central := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [normal,shells,central]

/-- The identity is an exact similarity, before either perturbative
regime or any limit is introduced. -/
theorem conjugation (hk : 0 < k) (hb : 0 < b) (hm : 0 < m)
    (he : k*(k-l-1) = b*m) (γ : ℝ) :
    (rotate k b)⁻¹ * normal k l m γ * rotate k b = rotated k b l m γ := by
  have hn : (Real.sqrt k)^2+(Real.sqrt b)^2 = (Real.sqrt (k+b))^2 := by
    rw [Real.sq_sqrt hk.le,Real.sq_sqrt hb.le,Real.sq_sqrt (by positivity)]
  have ht := transport (by positivity) (Real.sq_sqrt hk.le) hn
    (link_right hk hb hm he) (link_left hk hb hm he)
  have hd : normal k l m γ * rotate k b = rotate k b * rotated k b l m γ := by
    rw [normal_parts,Matrix.sub_mul,Matrix.smul_mul,central_comm,rotated,Matrix.mul_sub,
      Matrix.mul_smul,rotate,ht]
  rw [Matrix.mul_assoc,hd,← Matrix.mul_assoc,(orthogonal hk hb).2,
    (orthogonal hk hb).1,Matrix.one_mul]

end Cells

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
