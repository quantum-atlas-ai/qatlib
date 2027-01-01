/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitObjective
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Diagonalization of the empirical three-parameter least-squares problem

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Finset Real
variable {n m i j k q : ℕ} {a b c d s t x y z u v r p h l g ε δ : ℝ}

namespace TripleFit

variable {N H M J B L U : ℕ} {ξ η : ℝ}

namespace Moments

variable (m : Moments)

/-- The centered log-size sum of squares, times the sample count. -/
def varX := m.count*m.xx-m.x*m.x

/-- The mixed centered sum of the two columns. -/
def covXZ := m.count*m.xz-m.x*m.z

/-- The centered residual-size sum of squares. -/
def varZ := m.count*m.zz-m.z*m.z

/-- Centered product of the log size with the response. -/
def covXY := m.count*m.xy-m.x*m.y

/-- Centered product of the other column with the response. -/
def covZY := m.count*m.zy-m.z*m.y

/-- Denominator of the exponential-rate coefficient. -/
def det := m.varX*m.varZ-m.covXZ*m.covXZ

/-- Numerator of the same coefficient. -/
def num := m.varX*m.covZY-m.covXZ*m.covXY

/-- Residual after solving for the intercept. -/
def first (a p c : ℝ) := m.count*a+m.x*p+m.z*c-m.y

/-- Residual after the next elimination. -/
def second (p c : ℝ) := m.varX*p+m.covXZ*c-m.covXY

/-- Exact normal equations after triangular elimination. -/
def Solves (a p c : ℝ) :=
  m.first a p c = 0 ∧ m.second p c = 0 ∧ m.det*c-m.num = 0

private theorem center (a p c : ℝ) :
    m.count*m.poly a p c + m.y^2 =
    m.first a p c^2+(m.varX*p^2+m.varZ*c^2+2*m.covXZ*p*c-2*m.covXY*p-2*m.covZY*c) := by
  unfold poly first varX varZ covXZ covXY covZY
  ring

private theorem eliminate (p c : ℝ) :
    m.varX*(m.varX*p^2+m.varZ*c^2+2*m.covXZ*p*c-2*m.covXY*p-2*m.covZY*c)+m.covXY^2 =
    m.second p c^2+(m.det*c^2-2*m.num*c) := by
  unfold second det num
  ring

/-- Sum of squares identity. It implies both a minimum and uniqueness
when all three pivots are positive. -/
theorem squares (a p c : ℝ) :
    m.det*(m.varX*(m.count*m.poly a p c+m.y^2)+m.covXY^2)+m.num^2 =
      m.det*m.varX*m.first a p c^2+m.det*m.second p c^2+(m.det*c-m.num)^2 := by
  rw [m.center,mul_add m.varX,add_assoc (m.varX*_ ^2),m.eliminate]
  ring

/-- Solve the three triangular equations without square roots. -/
theorem solve (hn : 0 < m.count) (hv : 0 < m.varX) (hd : 0 < m.det) :
    ∃ a p, m.Solves a p (m.num/m.det) := by
  let c := m.num/m.det
  let p := (m.covXY-m.covXZ*c)/m.varX
  refine ⟨(m.y-m.x*p-m.z*c)/m.count,p,?_,?_,?_⟩
  · rw [first,mul_div_cancel₀ _ hn.ne']
    unfold c
    ring
  · unfold p c
    rw [second,mul_div_cancel₀ _ hv.ne']
    ring
  rw [mul_div_cancel₀ _ hd.ne',sub_self]

end Moments

end TripleFit

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
