/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.Truncation
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Residual tests for the fourth-order root positions

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {m k p : ℕ} {a b d t x g w γ u v : ℝ}


namespace Leading

/-- A candidate with an adjustable fourth-order coefficient. -/
def trial (d x z : ℝ) := third d x + x^4*z

/-- The divided background residual after the adjustment. -/
def backgroundTest (d x z : ℝ) := backgroundTail d x +
  z*(trial d x z + third d x + rate d x)

/-- The divided marked residual after the adjustment. -/
def markedTest (d x z : ℝ) :=
  let a := trial d x z
  let b := third d x
  let g := rate d x
  markedTail d x + z*(a^2+a*b+b^2+(1+g)*(a+b)+(g-(d-1)*g^2*x))

/-- Factoring the difference of the quadratic at the two test points. -/
theorem background_test (d x a : ℝ) :
    background d x (trial d x a) = x^4*backgroundTest d x a := by
  have h := background_third d x
  unfold background at h ⊢
  unfold backgroundTest trial
  linear_combination h

/-- Factoring the difference of the cubic at the two test points. -/
theorem marked_test (d x a : ℝ) :
    marked d x (trial d x a) = x^4*markedTest d x a := by
  have h := marked_third d x
  unfold marked cubic at h ⊢
  unfold markedTest trial
  dsimp only
  linear_combination h

/-- The exact fourth-order coefficient of the background branch. -/
def fourthU (d : ℝ) := 18*d^4

/-- The exact fourth-order coefficient of the marked branch. -/
def fourthV (d : ℝ) := 18*d^4+20*d^3

/-- The background test changes from positive to negative at its root. -/
theorem background_limit (d a : ℝ) :
    Tendsto (fun m : ℕ => backgroundTest d (1/m) a) atTop (𝓝 (2*(fourthU d-a))) := by
  have ht : Continuous (fun x => backgroundTest d x a) := by
    unfold backgroundTest backgroundTail trial third rate
    fun_prop
  have he : backgroundTest d 0 a = 2*(fourthU d-a) := by
    unfold backgroundTest backgroundTail trial third rate fourthU
    ring
  rw [← he]
  exact (ht.tendsto 0).comp (tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ))

/-- The marked test changes in the opposite direction. -/
theorem marked_limit (d a : ℝ) :
    Tendsto (fun m : ℕ => markedTest d (1/m) a) atTop (𝓝 (2*(a-fourthV d))) := by
  have ht : Continuous (fun x => markedTest d x a) := by
    unfold markedTest markedTail trial third rate
    dsimp only
    fun_prop
  have he : markedTest d 0 a = 2*(a-fourthV d) := by
    unfold markedTest markedTail trial third rate fourthV
    dsimp only
    ring
  rw [← he]
  exact (ht.tendsto 0).comp (tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ))

end Leading

end Qatlib.Papers.WongMultimark16.Search.Physical
