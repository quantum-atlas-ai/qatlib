/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.EchoEnergy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fourth-order separation of the star phase from the target phase

We use the normalized local Hamiltonian assumption in Lemma 3 of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

open PhaseCircuit

variable {D r n m k L : ℕ} {t δ a b c d h E F x y : ℝ}
variable {σ : Fin D ≃ (Fin (r+r+1) → Bool)} {j : Fin (r+r+1)}
variable {i l : Fin r} {u v z : Fin D}
variable {P Q A B : Matrix (Fin D) (Fin D) ℂ}
variable {f g : Fin D → ℂ}

open Real

/-- A function with zero initial value and nonnegative derivative on the
quarter interval stays nonnegative there. -/
theorem positive_from_derivative {f g : ℝ → ℝ} (h₀ : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Set.Icc (0:ℝ) (1/4), 0 ≤ g x) :
    ∀ x ∈ Set.Icc (0:ℝ) (1/4), 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Icc (0:ℝ) (1/4)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hd x).deriv]
    exact hg x (interior_subset hx)
  intro x hx
  exact h₀.ge.trans (hm ⟨le_rfl, by norm_num⟩ hx hx.1)

/-- Reduced phase difference minus a rational quartic lower bound. -/
def defect (a x : ℝ) := (1 + cos (2*x))/2 - cos (a*x) - x^4/8

/-- First derivative of the reduced phase difference. -/
def slope (a x : ℝ) := -sin (2*x) + a*sin (a*x) - x^3/2

/-- Curvature specialized to a squared frequency ratio of two. -/
def bend (a x : ℝ) := -2*cos (2*x) + 2*cos (a*x) - 3*x^2/2

/-- Third derivative at that same frequency ratio. -/
def third (a x : ℝ) := 4*sin (2*x) - 2*a*sin (a*x) - 3*x

/-- A scaled cosine derivative, retaining the chain factor. -/
theorem cos_deriv (a x : ℝ) : HasDerivAt (fun y => cos (a*y)) (-sin (a*x)*a) x := by
  simpa using ((hasDerivAt_id' x).const_mul a).cos

/-- Corresponding scaled sine derivative. -/
theorem sin_deriv (a x : ℝ) : HasDerivAt (fun y => sin (a*y)) (cos (a*x)*a) x := by
  simpa using ((hasDerivAt_id' x).const_mul a).sin

/-- First step of the comparison by successive derivatives. -/
theorem defect_deriv (a x : ℝ) : HasDerivAt (defect a) (slope a x) x := by
  convert ((((cos_deriv 2 x).const_add 1).div_const 2).sub (cos_deriv a x)).sub
    (((hasDerivAt_id' x).pow 4).div_const 8) using 1
  · rfl
  unfold slope
  norm_num
  ring

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star
