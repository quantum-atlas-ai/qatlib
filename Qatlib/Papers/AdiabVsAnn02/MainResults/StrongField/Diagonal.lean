/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Root
public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Balance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Diagonal terms of the physical Hamiltonian in the chosen coordinates
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Real Matrix Finset BushGap Tunneling Coherent

variable {n : ℕ} {d s : ℝ}

namespace Frame
variable (F : Frame d s)

/-- Energy of the selected product state in the original Hamiltonian. -/
def reference (n : ℕ) :=
  (1-s)*(strength n d/2*(1-F.h)+(n:ℝ)/2*(1-F.r)) +
    s*((n:ℝ)*(1-F.P)/2*((1-F.Q)/2)+(1+F.Q)/2)

/-- Fixed-level term after the ordinary-bit rotation only. -/
def rawDiag (n j : ℕ) (u v : ℝ) :=
  (1-s)*(strength n d/2*(u-v)^2+((n:ℝ)-F.r*(n-2*j))/2*(u^2+v^2)) +
    s*(((n:ℝ)*(1-F.P)/2+F.P*j)*u^2+v^2)

/-- Neighboring edge after the ordinary-bit rotation only. -/
def rawPair (n j : ℕ) (u v a b : ℝ) :=
  edge n j*(s*F.r*u*a-(1-s)*F.P*(u*a+v*b))

private theorem diagonal_terms (n j : ℕ) (x y : ℝ) :
    F.rawDiag n j (F.onRoot x y) (F.offRoot x y) = F.reference n*(x^2+y^2) +
      ((1-s)*F.r+s*(1-F.Q)/2*F.P)*j*(x^2+y^2)+
      ((1-s)*d*F.h+s*(1-F.P)/2*F.Q)*n*y^2+
      (s*(1-F.P)/2*F.h-(1-s)*d*F.Q)*n*x*y+
      s*F.P*F.Q*j*y^2+s*F.P*F.h*j*x*y+F.correction x y := by
  rw [rawDiag,F.root_diff,F.root_on_sq,F.root_off_sq]
  unfold reference strength correction tailY tailX
  ring

/-- Final diagonal expression, including the finite extra-root correction. -/
theorem raw_diag (n j : ℕ) (x y : ℝ) :
    F.rawDiag n j (F.onRoot x y) (F.offRoot x y) =
      F.reference n*(x^2+y^2)+F.diag n j x y := by
  rw [F.diagonal_terms,F.leaf_diag,F.root_diag,F.cancel_root,F.fixed_level]
  unfold diag f
  ring

/-- Final edge expression, with only a double transition and the
ordinary transition at an already excited root. -/
theorem raw_pair (n j : ℕ) (x y a b : ℝ) :
    F.rawPair n j (F.onRoot x y) (F.offRoot x y) (F.onRoot a b) (F.offRoot a b) =
      F.pair n j x y a b := by
  rw [rawPair,F.root_dot,mul_assoc (s*F.r),F.root_on,pair]
  rw [mul_comm 2 (edge n j),mul_assoc (edge n j)]
  apply congrArg (edge n j * ·)
  linarith only [congrArg (· * (x*a+y*b)) F.cancel_leaf,
    congrArg (· * (x*b+a*y)) F.mixed,congrArg (· * y * b) F.excited]

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
